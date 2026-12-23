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

open FractionalPower Filter Topology

/-! ### Excluded points

A rule may leave out points (`CRule.excluded`): `∫ sin(c + d x)/(c + d x) dx` as a residual
integral has no value where `c + d x = 0`.  Its statement then has two parts:

* the excluded points are isolated (`ExcludedIsolated`): around every point near which the
  integrand is defined, every other nearby point is claimed.  So an exclusion cannot hide a
  region, and a rule that excludes everything is false, not vacuous;
* the ordinary statement for the integrand `away F es`, which has the value of `F` and is
  defined where `F` is and every `e ∈ es` is defined and not `0` (`defined_away`,
  `eval_away`).

With no excluded points the statement is the ordinary one, by definition. -/

/-- `F` away from the zeros of `es`: `F + 0/e₁ + 0/e₂ + …`. -/
def away (F : Expr) : List Expr → Expr
  | [] => F
  | e :: es => .app2 .add (away F es) (.app2 .div (.int 0) e)

section Away

variable [Field α]

theorem defined_away (I : Interp α) (env : String → α) (F : Expr) (es : List Expr) :
    Defined I env (away F es) ↔
      Defined I env F ∧ ∀ e ∈ es, Defined I env e ∧ eval I env e ≠ 0 := by
  induction es with
  | nil => simp [away]
  | cons e es ih => simp only [away, Defined, ih, true_and, List.forall_mem_cons]; tauto

theorem eval_away (I : Interp α) (env : String → α) (F : Expr) (es : List Expr) :
    eval I env (away F es) = eval I env F := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [away, eval, ih]

theorem definedF_away (I : Interp α) (P : PowerExt I) (env : String → α) (F : Expr)
    (es : List Expr) :
    DefinedF I P env (away F es) ↔
      DefinedF I P env F ∧ ∀ e ∈ es, DefinedF I P env e ∧ evalF I P env e ≠ 0 := by
  induction es with
  | nil => simp [away]
  | cons e es ih => simp only [away, DefinedF, ih, true_and, List.forall_mem_cons]; tauto

theorem evalF_away (I : Interp α) (P : PowerExt I) (env : String → α) (F : Expr)
    (es : List Expr) : evalF I P env (away F es) = evalF I P env F := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [away, evalF, ih]

end Away

/-- The excluded points are isolated: wherever `F` is defined near `t`, at every nearby point
other than `t` each `e ∈ es` is defined and not `0`. -/
def ExcludedIsolated {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (x : String)
    (cs : List Cond) (F : Expr) (es : List Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      ∀ e ∈ es, ∀ᶠ v in 𝓝[≠] t, Defined I (Function.update env x v) e ∧
        eval I (Function.update env x v) e ≠ 0

/-- `ExcludedIsolated` in the extension `fractional_powers/1`. -/
def ExcludedIsolatedF {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I)
    (x : String) (cs : List Cond) (F : Expr) (es : List Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F) →
      ∀ e ∈ es, ∀ᶠ v in 𝓝[≠] t, DefinedF I P (Function.update env x v) e ∧
        evalF I P (Function.update env x v) e ≠ 0

/-- The statement of a rule in an interpretation, with the integrand `F` (every shape). -/
def CRule.HoldsShapeOf {𝕜 : Type} [NontriviallyNormedField 𝕜] (r : CRule) (I : Interp 𝕜)
    (F : Expr) : Prop :=
  match r.shape with
  | .deriv => DerivHoldsUnder I r.x r.conditions F r.result
  | .limit => LimitHolds I r.x r.point F r.result
  | .antideriv => AntiderivHoldsUnder I r.x r.conditions F r.result
  | .antiderivRec => AntiderivRecHolds I r.x r.conditions F r.result r.integrals
  | .antiderivSubst =>
    AntiderivSubstHolds I r.x r.conditions F r.result r.integrals r.substs
  | .antiderivShared => AntiderivSharedHolds I r.x r.conditions F r.result r.integrals

/-- The statement of a rule in an interpretation: away from its excluded points, which are
isolated. -/
def CRule.HoldsShape {𝕜 : Type} [NontriviallyNormedField 𝕜] (r : CRule) (I : Interp 𝕜) :
    Prop :=
  match r.excluded with
  | [] => r.HoldsShapeOf I r.body
  | e :: es => ExcludedIsolated I r.x r.conditions r.body (e :: es) ∧
      r.HoldsShapeOf I (away r.body (e :: es))

/-- **The core v2 statement.**  The heads `hs` are supported in the domain,
and for every open part giving them their meaning (function metavariables and
every other symbol arbitrary), the rule holds. -/
def CRule.HoldsX (hs : List HeadSem) (r : CRule) : Domain → Prop
  | .real => Supported HeadSem.real hs ∧
      ∀ E : Ext ℝ, E.Admits HeadSem.real hs → r.HoldsShape (Interp.real.withExt E)
  | .complex => Supported HeadSem.complex hs ∧
      ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → r.HoldsShape (Interp.complex.withExt E)
  | .boolean => False

/-- `CRule.HoldsShapeOf` in the extension `fractional_powers/1`, in an interpretation and power
extension. -/
def CRule.HoldsShapeOfF {𝕜 : Type} [NontriviallyNormedField 𝕜] (r : CRule) (I : Interp 𝕜)
    (P : PowerExt I) (F : Expr) : Prop :=
  match r.shape with
  | .deriv => DerivHoldsUnderF I P r.x r.conditions F r.result
  | .limit => LimitHoldsF I P r.x r.point F r.result
  | .antideriv => AntiderivHoldsUnderF I P r.x r.conditions F r.result
  | .antiderivRec => AntiderivRecHoldsF I P r.x r.conditions F r.result r.integrals
  | .antiderivSubst =>
    AntiderivSubstHoldsF I P r.x r.conditions F r.result r.integrals r.substs
  | .antiderivShared => AntiderivSharedHoldsF I P r.x r.conditions F r.result r.integrals

/-- `CRule.HoldsShape` in the extension `fractional_powers/1`. -/
def CRule.HoldsShapeF {𝕜 : Type} [NontriviallyNormedField 𝕜] (r : CRule) (I : Interp 𝕜)
    (P : PowerExt I) : Prop :=
  match r.excluded with
  | [] => r.HoldsShapeOfF I P r.body
  | e :: es => ExcludedIsolatedF I P r.x r.conditions r.body (e :: es) ∧
      r.HoldsShapeOfF I P (away r.body (e :: es))

/-- The real power extension, over an interpretation with an open part. -/
noncomputable def _root_.OSR.FractionalPower.PowerExt.realWith (E : Ext ℝ) : PowerExt (Interp.real.withExt E) where
  pow u p := u ^ p
  powDefined u p := 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)

/-- The complex power extension, over an interpretation with an open part. -/
noncomputable def _root_.OSR.FractionalPower.PowerExt.complexWith (E : Ext ℂ) : PowerExt (Interp.complex.withExt E) where
  pow u p := u ^ p
  powDefined u p := u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)

/-! ### Branch cuts

A result may have a function with a branch cut where the integrand has none: `ln(x)` for the
integrand `1/x`, or `PolyLog[2, c x]`.  Such a rule lists the arguments that have to stay off the
cut `(-∞, 0]`, for each domain (`CRule.offCutReal`, `CRule.offCutComplex`; here `x` and `1 - c x`
for both).  Its statement has two parts:

* enough is left.  Over ℂ the points left out contain no open region (`CutThin`).  Over ℝ, where a
  cut is an interval, some open interval is left for every choice of the parameters for which the
  integrand is defined on one (`CutCovers`);
* the ordinary statement for the integrand `cutAway F es`, which has the value of `F` and is
  defined where `F` is and every `e ∈ es` is off the cut (`definedF_cutAway_real`,
  `definedF_cutAway_complex`, `evalF_cutAway`).

With an empty list the statement is the ordinary one, by definition. -/

/-- `F` where the expressions `es` are off the cut `(-∞, 0]`: `F + 0 e₁^(1/2) + 0 e₂^(1/2) + …`. -/
def cutAway (F : Expr) : List Expr → Expr
  | [] => F
  | e :: es => .app2 .add (cutAway F es)
      (.app2 .mul (.int 0) (.pow e (.app2 .div (.int 1) (.int 2))))

/-- Over ℂ: wherever `F` is defined near `t`, there are points arbitrarily close to `t` near which
every `e ∈ es` is off the cut. -/
def CutThin {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I)
    (x : String) (cs : List Cond) (F : Expr) (es : List Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F) →
      ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, DefinedF I P (Function.update env x v) (cutAway F es)

/-- Over ℝ: if `F` is defined near some point, there is a point near which it is defined and every
`e ∈ es` is off the cut. -/
def CutCovers {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I)
    (x : String) (cs : List Cond) (F : Expr) (es : List Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) →
    (∃ t, ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F) →
      ∃ s, ∀ᶠ v in 𝓝 s, DefinedF I P (Function.update env x v) (cutAway F es)

/-- The rule for the integrand `cutAway r.body es`. -/
def CRule.offCut (r : CRule) (es : List Expr) : CRule := { r with body := cutAway r.body es }

/-- `CRule.HoldsShapeF` off the branch cuts `es`, of which `Enough` says that they leave enough. -/
def CRule.HoldsOffCutF {𝕜 : Type} [NontriviallyNormedField 𝕜] (r : CRule) (I : Interp 𝕜)
    (P : PowerExt I) (Enough : String → List Cond → Expr → List Expr → Prop) : List Expr → Prop
  | [] => r.HoldsShapeF I P
  | e :: es => Enough r.x r.conditions r.body (e :: es) ∧ (r.offCut (e :: es)).HoldsShapeF I P

/-- **The core v2 statement in `fractional_powers/1`.** -/
def CRule.HoldsFX (hs : List HeadSem) (r : CRule) : Domain → Prop
  | .real => Supported HeadSem.real hs ∧
      ∀ E : Ext ℝ, E.Admits HeadSem.real hs →
        r.HoldsOffCutF (Interp.real.withExt E) (PowerExt.realWith E)
          (CutCovers _ (PowerExt.realWith E)) r.offCutReal
  | .complex => Supported HeadSem.complex hs ∧
      ∀ E : Ext ℂ, E.Admits HeadSem.complex hs →
        r.HoldsOffCutF (Interp.complex.withExt E) (PowerExt.complexWith E)
          (CutThin _ (PowerExt.complexWith E)) r.offCutComplex
  | .boolean => False

/-- The rule needs no core v2 statement: no core v2 constructor in its body, point, result,
conditions and residual integrands, no shared integrals, and no excluded points or branch cuts. -/
def CRule.isV1 (r : CRule) : Bool :=
  r.body.isV1 && r.point.isV1 && r.result.isV1 &&
    r.integrals.all (·.2.isV1) && r.substs.all (·.2.isV1) &&
    r.conditions.all Cond.isV1 && r.shape != .antiderivShared &&
    r.excluded.isEmpty && r.offCutReal.isEmpty && r.offCutComplex.isEmpty

/-- The head symbols a rule uses (heads, binder heads and predicate heads). -/
def CRule.headSymbols (r : CRule) : List OMSymbol :=
  (r.body.headSymbols ++ r.point.headSymbols ++ r.result.headSymbols ++
    (r.integrals.flatMap (·.2.headSymbols)) ++ (r.substs.flatMap (·.2.headSymbols)) ++
    (r.conditions.flatMap Cond.headSymbols) ++
    ((r.excluded ++ r.offCutReal ++ r.offCutComplex).flatMap Expr.headSymbols)).eraseDups

end Calculus

end OSR
