module

public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PolyLog

@[expose] public section

/-!
# Logarithms and arctangents off their branch cuts

Over ℂ, `ln(z)` has a value for `z ≠ 0`, and no derivative on the cut `(-∞, 0)`; `arctan(z)` has a
value for `z ≠ ±i`, and no derivative where `1 + z²` is a negative real number.  A proof that
differentiates these functions wherever they are defined therefore covers ℝ only.

`offLog I` is the complex interpretation in which they are defined only off their cuts.  Such a
proof covers it too, and `antiderivRecHoldsF_offCut` carries the result back: a rule holds off the
cuts if it holds in `offLog`, and `CRule.offCutComplex` lists `z` for every `ln(z)` and `1 + z²` for every
`arctan(z)` in the integrand (`Listed`).
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The complex interpretation, with `ln` and `arctan` defined only off their branch cuts. -/
noncomputable def offLog (E : Ext ℂ) : Interp ℂ :=
  { Interp.complex.withExt E with
    lnDefined := fun z => z ∈ Complex.slitPlane
    arctanDefined := fun z => 1 + z ^ 2 ∈ Complex.slitPlane }

/-- `PowerExt.complexWith` over `offLog`. -/
noncomputable def offLogPower (E : Ext ℂ) : PowerExt (offLog E) where
  pow u p := u ^ p
  powDefined u p := u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)

/-- No `ln` or `arctan`. -/
def logFree : Expr → Bool
  | .app1 .ln _ | .app1 .arctan _ => false
  | .app1 _ a | .head _ a | .fn _ a => logFree a
  | .app2 _ a b | .pow a b | .cons a b | .bind _ _ a b => logFree a && logFree b
  | _ => true

/-- No `ln` or `arctan` in the body of a binder. -/
def plainBodies : Expr → Bool
  | .bind _ _ bs as => logFree bs && plainBodies as
  | .app1 _ a | .head _ a | .fn _ a => plainBodies a
  | .app2 _ a b | .pow a b | .cons a b => plainBodies a && plainBodies b
  | _ => true

local instance memDecidable (a : Expr) (es : List Expr) : Decidable (a ∈ es) :=
  @List.instDecidableMemOfLawfulBEq _ instBEqOfDecidableEq inferInstance a es

/-- `z` is listed in `es` for every `ln(z)` in the expression, and `1 + z²` for every `arctan(z)`. -/
def Listed (es : List Expr) : Expr → Bool
  | .app1 .ln a => decide (a ∈ es) && Listed es a
  | .app1 .arctan a => decide (.app2 .add (.int 1) (.pow a (.int 2)) ∈ es) && Listed es a
  | .app1 _ a | .head _ a | .fn _ a | .bind _ _ _ a => Listed es a
  | .app2 _ a b | .pow a b | .cons a b => Listed es a && Listed es b
  | _ => true

variable {E : Ext ℂ}

/-! Values do not depend on where functions are defined. -/

theorem eval_offLog_and (e : Expr) : ∀ env : String → ℂ,
    eval (offLog E) env e = eval (Interp.complex.withExt E) env e ∧
    evalArgs (offLog E) env e = evalArgs (Interp.complex.withExt E) env e ∧
    ∀ x, evalBodies (offLog E) env x e = evalBodies (Interp.complex.withExt E) env x e := by
  induction e with
  | var _ => exact fun _ => ⟨rfl, rfl, fun _ => rfl⟩
  | int _ => exact fun _ => ⟨rfl, rfl, fun _ => rfl⟩
  | const c => exact fun _ => ⟨by cases c; rfl, rfl, fun _ => rfl⟩
  | app1 o a ih =>
    refine fun env => ⟨?_, rfl, fun _ => rfl⟩
    have := (ih env).1
    cases o <;> simp only [eval, this] <;> rfl
  | app2 o a b iha ihb =>
    refine fun env => ⟨?_, rfl, fun _ => rfl⟩
    have h1 := (iha env).1
    have h2 := (ihb env).1
    cases o <;> simp only [eval, h1, h2] <;> rfl
  | pow a b iha ihb =>
    refine fun env => ⟨?_, rfl, fun _ => rfl⟩
    simp only [eval, (iha env).1, (ihb env).1]; rfl
  | nil => exact fun _ => ⟨rfl, rfl, fun _ => rfl⟩
  | cons a b iha ihb =>
    exact fun env => ⟨rfl, by simp only [evalArgs, (iha env).1, (ihb env).2.1],
      fun x => by simp only [evalBodies, (iha _).1, (ihb env).2.2 x]⟩
  | head s a ih => exact fun env => ⟨by simp only [eval, (ih env).2.1]; rfl, rfl, fun _ => rfl⟩
  | fn f a ih => exact fun env => ⟨by simp only [eval, (ih env).2.1]; rfl, rfl, fun _ => rfl⟩
  | bind s x bs as ihb iha =>
    exact fun env => ⟨by simp only [eval, (iha env).2.1, (ihb env).2.2 x]; rfl, rfl, fun _ => rfl⟩

variable {env : String → ℂ}

theorem evalF_offLog_and (e : Expr) :
    evalF (offLog E) (offLogPower E) env e =
      evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env e ∧
    evalArgsF (offLog E) (offLogPower E) env e =
      evalArgsF (Interp.complex.withExt E) (PowerExt.complexWith E) env e := by
  induction e with
  | var _ => exact ⟨rfl, rfl⟩
  | int _ => exact ⟨rfl, rfl⟩
  | const c => exact ⟨by cases c; rfl, rfl⟩
  | app1 o a ih =>
    refine ⟨?_, rfl⟩
    have := ih.1
    cases o <;> simp only [evalF, this] <;> rfl
  | app2 o a b iha ihb =>
    refine ⟨?_, rfl⟩
    have h1 := iha.1
    have h2 := ihb.1
    cases o <;> simp only [evalF, h1, h2] <;> rfl
  | pow a b iha ihb => exact ⟨by simp only [evalF, iha.1, ihb.1]; rfl, rfl⟩
  | nil => exact ⟨rfl, rfl⟩
  | cons a b iha ihb => exact ⟨rfl, by simp only [evalArgsF, iha.1, ihb.2]⟩
  | head s a ih => exact ⟨by simp only [evalF, ih.2]; rfl, rfl⟩
  | fn f a ih => exact ⟨by simp only [evalF, ih.2]; rfl, rfl⟩
  | bind s x bs as _ iha =>
    exact ⟨by simp only [evalF, iha.2, (eval_offLog_and bs env).2.2 x]; rfl, rfl⟩

theorem evalF_offLog (e : Expr) :
    evalF (offLog E) (offLogPower E) env e =
      evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env e :=
  (evalF_offLog_and e).1

/-- Without `ln` and `arctan`, nothing changes. -/
theorem defined_offLog_and (e : Expr) : logFree e = true → ∀ env : String → ℂ,
    (Defined (offLog E) env e ↔ Defined (Interp.complex.withExt E) env e) ∧
    (DefinedArgs (offLog E) env e ↔ DefinedArgs (Interp.complex.withExt E) env e) ∧
    ∀ x, (DefinedSomewhere (offLog E) env x e ↔
        DefinedSomewhere (Interp.complex.withExt E) env x e) ∧
      evalFns (offLog E) env x e = evalFns (Interp.complex.withExt E) env x e := by
  induction e with
  | var _ | int _ | const _ => exact fun _ _ => ⟨.rfl, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
  | app1 o a ih =>
    refine fun h env => ⟨?_, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
    cases o
    case ln => simp [logFree] at h
    case arctan => simp [logFree] at h
    all_goals
      simp only [Defined, (ih h env).1, (eval_offLog_and a env).1]
      try rfl
  | app2 o a b iha ihb =>
    refine fun h env => ⟨?_, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
    simp only [logFree, Bool.and_eq_true] at h
    have h1 := (iha h.1 env).1
    have h2 := (ihb h.2 env).1
    cases o <;> simp only [Defined, h1, h2, (eval_offLog_and a env).1, (eval_offLog_and b env).1]
      <;> try rfl
  | pow a b iha ihb =>
    refine fun h env => ⟨?_, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
    simp only [logFree, Bool.and_eq_true] at h
    simp only [Defined, (iha h.1 env).1, (ihb h.2 env).1, (eval_offLog_and a env).1,
      (eval_offLog_and b env).1]
    rfl
  | nil => exact fun _ _ => ⟨.rfl, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
  | cons a b iha ihb =>
    intro h env
    simp only [logFree, Bool.and_eq_true] at h
    refine ⟨.rfl, by simp only [DefinedArgs, (iha h.1 env).1, (ihb h.2 env).2.1], fun x => ⟨?_, ?_⟩⟩
    · simp only [DefinedSomewhere, (iha h.1 _).1, ((ihb h.2 env).2.2 x).1]
    · simp only [evalFns, (iha h.1 _).1, (eval_offLog_and a _).1, ((ihb h.2 env).2.2 x).2]
  | head s a ih =>
    refine fun h env => ⟨?_, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
    simp only [Defined, (ih h env).2.1, (eval_offLog_and a env).2.1]; rfl
  | fn f a ih =>
    refine fun h env => ⟨?_, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
    simp only [Defined, (ih h env).2.1, (eval_offLog_and a env).2.1]; rfl
  | bind s x bs as ihb iha =>
    refine fun h env => ⟨?_, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
    simp only [logFree, Bool.and_eq_true] at h
    simp only [Defined, (iha h.2 env).2.1, ((ihb h.1 env).2.2 x).1, ((ihb h.1 env).2.2 x).2,
      (eval_offLog_and as env).2.1]
    rfl

/-- What is defined in `offLog` is defined. -/
theorem definedF_of_offLog_and (e : Expr) : (plainBodies e = true →
    DefinedF (offLog E) (offLogPower E) env e →
      DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env e) ∧
    (plainBodies e = true → DefinedArgsF (offLog E) (offLogPower E) env e →
      DefinedArgsF (Interp.complex.withExt E) (PowerExt.complexWith E) env e) := by
  induction e with
  | var _ | int _ | const _ => exact ⟨fun _ _ => trivial, fun _ h => h⟩
  | app1 o a ih =>
    refine ⟨fun h hd => ?_, fun _ h => h⟩
    have h1 := ih.1 h
    have h2 := evalF_offLog (E := E) (env := env) a
    cases o
    case ln =>
      simp only [DefinedF, h2] at hd ⊢
      exact ⟨h1 hd.1, Complex.slitPlane_ne_zero hd.2⟩
    case arctan =>
      simp only [DefinedF, h2] at hd ⊢
      have h3 : 1 + evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env a ^ 2 ≠ 0 :=
        Complex.slitPlane_ne_zero hd.2
      exact ⟨h1 hd.1, fun h4 => h3 (by rw [h4, Complex.I_sq]; ring),
        fun h4 => h3 (by rw [h4, neg_sq, Complex.I_sq]; ring)⟩
    all_goals
      simp only [DefinedF, h2] at hd ⊢
      first
        | exact h1 hd
        | exact ⟨h1 hd.1, hd.2⟩
  | app2 o a b iha ihb =>
    refine ⟨fun h hd => ?_, fun _ h => h⟩
    simp only [plainBodies, Bool.and_eq_true] at h
    have h1 := evalF_offLog (E := E) (env := env) a
    have h2 := evalF_offLog (E := E) (env := env) b
    cases o <;> simp only [DefinedF, h1, h2] at hd ⊢ <;>
      first
        | exact ⟨iha.1 h.1 hd.1, ihb.1 h.2 hd.2⟩
        | exact ⟨iha.1 h.1 hd.1, ihb.1 h.2 hd.2.1, hd.2.2⟩
  | pow a b iha ihb =>
    refine ⟨fun h hd => ?_, fun _ h => h⟩
    simp only [plainBodies, Bool.and_eq_true] at h
    simp only [DefinedF, evalF_offLog (E := E) (env := env) a,
      evalF_offLog (E := E) (env := env) b] at hd ⊢
    exact ⟨iha.1 h.1 hd.1, ihb.1 h.2 hd.2.1, hd.2.2⟩
  | nil => exact ⟨fun _ h => h, fun _ h => h⟩
  | cons a b iha ihb =>
    refine ⟨fun _ h => h, fun h hd => ?_⟩
    simp only [plainBodies, Bool.and_eq_true] at h
    exact ⟨iha.1 h.1 hd.1, ihb.2 h.2 hd.2⟩
  | head s a ih =>
    refine ⟨fun h hd => ?_, fun _ h => h⟩
    simp only [DefinedF, (evalF_offLog_and a).2] at hd ⊢
    exact ⟨ih.2 h hd.1, hd.2⟩
  | fn f a ih =>
    refine ⟨fun h hd => ?_, fun _ h => h⟩
    simp only [DefinedF, (evalF_offLog_and a).2] at hd ⊢
    exact ⟨ih.2 h hd.1, hd.2⟩
  | bind s x bs as _ iha =>
    refine ⟨fun h hd => ?_, fun _ h => h⟩
    simp only [plainBodies, Bool.and_eq_true] at h
    have h1 := (defined_offLog_and (E := E) bs h.1 env).2.2 x
    simp only [DefinedF, h1.1, h1.2, (evalF_offLog_and as).2] at hd ⊢
    exact ⟨iha.2 h.2 hd.1, hd.2⟩

/-- Where every expression of `es` is off the cut, what is defined is defined in `offLog`. -/
theorem definedF_offLog_and {es : List Expr}
    (hes : ∀ e ∈ es, evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env e ∈
      Complex.slitPlane) (e : Expr) : (plainBodies e = true → Listed es e = true →
    DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env e →
      DefinedF (offLog E) (offLogPower E) env e) ∧
    (plainBodies e = true → Listed es e = true →
      DefinedArgsF (Interp.complex.withExt E) (PowerExt.complexWith E) env e →
        DefinedArgsF (offLog E) (offLogPower E) env e) := by
  induction e with
  | var _ | int _ | const _ => exact ⟨fun _ _ _ => trivial, fun _ _ h => h⟩
  | app1 o a ih =>
    refine ⟨fun h hl hd => ?_, fun _ _ h => h⟩
    have h1 := ih.1 h
    have h2 := evalF_offLog (E := E) (env := env) a
    cases o
    case ln =>
      simp only [Listed, Bool.and_eq_true, decide_eq_true_eq] at hl
      simp only [DefinedF, h2] at hd ⊢
      exact ⟨h1 hl.2 hd.1, hes _ hl.1⟩
    case arctan =>
      simp only [Listed, Bool.and_eq_true, decide_eq_true_eq] at hl
      simp only [DefinedF, h2] at hd ⊢
      refine ⟨h1 hl.2 hd.1, ?_⟩
      have h3 := hes _ hl.1
      simp only [evalF, Int.cast_one, Int.cast_ofNat] at h3
      change 1 + evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env a ^ (2 : ℂ) ∈ _
        at h3
      rwa [Complex.cpow_ofNat] at h3
    all_goals
      simp only [DefinedF, h2] at hd ⊢
      first
        | exact h1 hl hd
        | exact ⟨h1 hl hd.1, hd.2⟩
  | app2 o a b iha ihb =>
    refine ⟨fun h hl hd => ?_, fun _ _ h => h⟩
    simp only [plainBodies, Listed, Bool.and_eq_true] at h hl
    have h1 := evalF_offLog (E := E) (env := env) a
    have h2 := evalF_offLog (E := E) (env := env) b
    cases o <;> simp only [DefinedF, h1, h2] at hd ⊢ <;>
      first
        | exact ⟨iha.1 h.1 hl.1 hd.1, ihb.1 h.2 hl.2 hd.2⟩
        | exact ⟨iha.1 h.1 hl.1 hd.1, ihb.1 h.2 hl.2 hd.2.1, hd.2.2⟩
  | pow a b iha ihb =>
    refine ⟨fun h hl hd => ?_, fun _ _ h => h⟩
    simp only [plainBodies, Listed, Bool.and_eq_true] at h hl
    simp only [DefinedF, evalF_offLog (E := E) (env := env) a,
      evalF_offLog (E := E) (env := env) b] at hd ⊢
    exact ⟨iha.1 h.1 hl.1 hd.1, ihb.1 h.2 hl.2 hd.2.1, hd.2.2⟩
  | nil => exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  | cons a b iha ihb =>
    refine ⟨fun _ _ h => h, fun h hl hd => ?_⟩
    simp only [plainBodies, Listed, Bool.and_eq_true] at h hl
    exact ⟨iha.1 h.1 hl.1 hd.1, ihb.2 h.2 hl.2 hd.2⟩
  | head s a ih =>
    refine ⟨fun h hl hd => ?_, fun _ _ h => h⟩
    simp only [DefinedF, (evalF_offLog_and a).2] at hd ⊢
    exact ⟨ih.2 h hl hd.1, hd.2⟩
  | fn f a ih =>
    refine ⟨fun h hl hd => ?_, fun _ _ h => h⟩
    simp only [DefinedF, (evalF_offLog_and a).2] at hd ⊢
    exact ⟨ih.2 h hl hd.1, hd.2⟩
  | bind s x bs as _ iha =>
    refine ⟨fun h hl hd => ?_, fun _ _ h => h⟩
    simp only [plainBodies, Bool.and_eq_true] at h
    have h1 := (defined_offLog_and (E := E) bs h.1 env).2.2 x
    simp only [DefinedF, h1.1, h1.2, (evalF_offLog_and as).2] at hd ⊢
    exact ⟨iha.2 h.2 hl hd.1, hd.2⟩

/-- A condition without `ln` or `arctan`. -/
def plainCond : Cond → Bool
  | .ne a b | .gt a b | .eq a b | .ge a b =>
    plainBodies a && plainBodies b && Listed [] a && Listed [] b
  | .int a | .nint a | .rat a | .nrat a | .defined a => plainBodies a && Listed [] a
  | .or c d => plainCond c && plainCond d
  | .pred _ _ b a => logFree b && plainBodies a && Listed [] a

theorem condF_offLog : ∀ {c : Cond}, plainCond c = true →
    CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c →
      CondF (offLog E) (offLogPower E) env c
  | .ne a b, h, hc | .gt a b, h, hc | .eq a b, h, hc | .ge a b, h, hc => by
    simp only [plainCond, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have k1 := (definedF_offLog_and (E := E) (env := env) (es := []) (by simp) a).1 h1 h3
    have k2 := (definedF_offLog_and (E := E) (env := env) (es := []) (by simp) b).1 h2 h4
    simp only [CondF, evalF_offLog (E := E) (env := env) a,
      evalF_offLog (E := E) (env := env) b] at hc ⊢
    exact ⟨k1 hc.1, k2 hc.2.1, hc.2.2⟩
  | .int a, h, hc | .nint a, h, hc | .rat a, h, hc | .nrat a, h, hc => by
    simp only [plainCond, Bool.and_eq_true] at h
    have k1 := (definedF_offLog_and (E := E) (env := env) (es := []) (by simp) a).1 h.1 h.2
    simp only [CondF, evalF_offLog (E := E) (env := env) a] at hc ⊢
    exact ⟨k1 hc.1, hc.2⟩
  | .defined a, h, hc => by
    simp only [plainCond, Bool.and_eq_true] at h
    exact (definedF_offLog_and (E := E) (env := env) (es := []) (by simp) a).1 h.1 h.2 hc
  | .or c d, h, hc => by
    simp only [plainCond, Bool.and_eq_true] at h
    exact hc.imp (condF_offLog h.1) (condF_offLog h.2)
  | .pred s x b a, h, hc => by
    simp only [plainCond, Bool.and_eq_true] at h
    have h1 := (defined_offLog_and (E := E) b h.1.1 env).2.2 x
    simp only [CondF, h1.1, h1.2, (evalF_offLog_and a).2] at hc ⊢
    exact ⟨(definedF_offLog_and (E := E) (env := env) (es := []) (by simp) a).2 h.1.2 h.2 hc.1,
      hc.2⟩

variable {x : String} {cs : List Cond} {F G : Expr} {es : List Expr}
  {ints : List (String × Expr)}

/-- A rule holds off the cuts over ℂ if it holds in `offLog`. -/
theorem antiderivRecHoldsF_offCut (hF : plainBodies F = true) (hG : plainBodies G = true)
    (hi : ∀ i ∈ ints, plainBodies i.2 = true) (hl : Listed es F = true)
    (hcs : ∀ c ∈ cs, plainCond c = true)
    (h : AntiderivRecHoldsF (offLog E) (offLogPower E) x cs F G ints) :
    AntiderivRecHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) x cs
      (cutAway F es) G ints := by
  intro env hc t ht
  have ht' := ht.mono fun v hv => (definedF_cutAway_complex F es).1 hv
  obtain ⟨h1, h2⟩ := h env (fun c hm => condF_offLog (hcs c hm) (hc c hm)) t
    (ht'.mono fun v hv => (definedF_offLog_and (fun e he => (hv.2 e he).2) F).1 hF hl hv.1)
  refine ⟨fun i him => (h1 i him).mono fun v => (definedF_of_offLog_and i.2).1 (hi i him),
    fun Φ hΦ => ?_⟩
  obtain ⟨h3, h4⟩ := h2 Φ fun i him => by
    rw [evalF_offLog i.2]; exact hΦ i him
  refine ⟨h3.mono fun v => (definedF_of_offLog_and G).1 hG, ?_⟩
  simp only [evalF_offLog] at h4
  simpa only [evalF_cutAway] using h4

/-- `antiderivRecHoldsF_offCut` for a rule without residual integrals. -/
theorem antiderivHoldsUnderF_offCut (hF : plainBodies F = true) (hG : plainBodies G = true)
    (hl : Listed es F = true) (hcs : ∀ c ∈ cs, plainCond c = true)
    (h : AntiderivHoldsUnderF (offLog E) (offLogPower E) x cs F G) :
    AntiderivHoldsUnderF (Interp.complex.withExt E) (PowerExt.complexWith E) x cs
      (cutAway F es) G := by
  intro env hc t ht
  have ht' := ht.mono fun v hv => (definedF_cutAway_complex F es).1 hv
  obtain ⟨h1, h2⟩ := h env (fun c hm => condF_offLog (hcs c hm) (hc c hm)) t
    (ht'.mono fun v hv => (definedF_offLog_and (fun e he => (hv.2 e he).2) F).1 hF hl hv.1)
  refine ⟨h1.mono fun v => (definedF_of_offLog_and G).1 hG, ?_⟩
  simp only [evalF_offLog] at h2
  simpa only [evalF_cutAway] using h2

/-- What `holdsFX_offCut` asks of a rule besides its proof; `by decide` shows it. -/
def offCutReady (r : CRule) : Bool :=
  decide (r.shape = .antideriv ∨ r.shape = .antiderivRec) && r.excluded.isEmpty &&
    !r.offCutComplex.isEmpty && plainBodies r.body && plainBodies r.result &&
    r.integrals.all (plainBodies ·.2) && Listed r.offCutComplex r.body && r.conditions.all plainCond

/-- **A rule off its branch cuts over ℂ**, from a proof in `offLog`. -/
theorem holdsFX_offCut {hs : List HeadSem} {r : CRule} (hr : offCutReady r = true)
    (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs →
      r.HoldsShapeF (offLog E) (offLogPower E)) : r.HoldsFX hs .complex := by
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E hE
  have h2 := h E hE
  simp only [offCutReady, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Bool.not_eq_true', List.all_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨hshape, hex⟩, hne⟩, hF⟩, hG⟩, hi⟩, hl⟩, hcs⟩ := hr
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · simp [hes] at hne
  · rw [hes] at h1 hl
    refine ⟨h1, ?_⟩
    simp only [CRule.HoldsShapeF, CRule.offCut, hex, CRule.HoldsShapeOfF] at h2 ⊢
    rcases hshape with hs | hs
    · simp only [hs] at h2 ⊢
      exact antiderivHoldsUnderF_offCut hF hG hl hcs h2
    · simp only [hs] at h2 ⊢
      exact antiderivRecHoldsF_offCut hF hG hi hl hcs h2

/-! ### What holds in `offLog` -/

theorem Laws.offLog (E : Ext ℂ) : Laws (offLog E) (offLogPower E) :=
  let L := Laws.complexWith E
  let K := L.pow
  let F := L.fn
  ⟨⟨K.ne_zero, K.int_defined, K.shift_defined, K.pow_add_int, K.pow_int, K.deriv, K.defined_nhds⟩,
    ⟨L.alg.add, L.alg.mul_int, L.alg.ne_zero, L.alg.mul_base,
      fun u p h => L.alg.const_base u p (Complex.slitPlane_ne_zero h)⟩,
    ⟨F.sin, F.cos, F.sq, F.cos_two, F.sin_two, F.sin_add, F.cos_add, F.tan_eq, F.cot_eq, F.sec_eq,
      F.csc_eq, F.tan_ne, F.sec_ne, F.cot_ne, F.csc_ne, F.tan_of, F.sec_of, F.cot_of, F.csc_of,
      F.exp, F.exp_ne, F.exp_add, F.sinh, F.cosh, F.hsq, F.sinh_def, F.cosh_def, F.half, F.sinh_exp,
      F.cosh_exp, F.exp_neg, F.tanh_eq, F.coth_eq, F.sech_eq, F.csch_eq, F.tanh_ne, F.sech_ne,
      F.coth_ne, F.csch_ne, F.tanh_of, F.sech_of, F.coth_of, F.csch_of⟩,
    L.root_sq, L.root_pow, L.pow_half, L.root_of_half, L.root_of_pos, L.root_zero,
    L.sinh_defined, L.cosh_defined⟩

theorem LogCalc.offLog (E : Ext ℂ) : LogCalc (offLog E) where
  ln _ h := Complex.hasDerivAt_log h
  ln_ne _ h := Complex.slitPlane_ne_zero h
  nhds _ h := Complex.isOpen_slitPlane.mem_nhds h

theorem OrdCalc.offLog (E : Ext ℂ) : OrdCalc (offLog E) :=
  ⟨OrdCalc.complex.ne, OrdCalc.complex.trans⟩

/-- Off the cut of `arctan(z)`, the logarithm in its definition is off its own cut. -/
theorem arctan_argument_mem {z : ℂ} (h : 1 + z ^ 2 ∈ Complex.slitPlane) :
    1 - z * Complex.I ≠ 0 ∧ (1 + z * Complex.I) / (1 - z * Complex.I) ∈ Complex.slitPlane := by
  have hf : 1 + z ^ 2 = (1 + z * Complex.I) * (1 - z * Complex.I) := by
    linear_combination z ^ 2 * Complex.I_sq
  have h2 : 1 - z * Complex.I ≠ 0 := fun h0 => Complex.slitPlane_ne_zero h (by rw [hf, h0, mul_zero])
  refine ⟨h2, by_contra fun hn => ?_⟩
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hn
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (1 + z * Complex.I) / (1 - z * Complex.I) = r :=
    ⟨_, Complex.ext rfl hn.2⟩
  rw [hr, Complex.ofReal_re] at hn
  have h3 : 1 + z * Complex.I = r * (1 - z * Complex.I) := (div_eq_iff h2).1 hr
  have h4 : (r : ℂ) + 1 ≠ 0 := fun h0 => two_ne_zero (α := ℂ) (by linear_combination h3 +
    (1 - z * Complex.I) * h0)
  have h5 : 1 - z * Complex.I = ((2 / (r + 1) : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff h4]
    linear_combination -h3
  have h6 : 1 + z ^ 2 = ((r * (2 / (r + 1)) ^ 2 : ℝ) : ℂ) := by
    rw [hf, h3, h5]; push_cast; ring
  rw [h6, Complex.ofReal_mem_slitPlane] at h
  exact absurd h (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hn.1 (sq_nonneg _)))

theorem hasDerivAt_arctan_complex {z : ℂ} (h : 1 + z ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt Complex.arctan (1 + z ^ 2)⁻¹ z := by
  obtain ⟨h1, h2⟩ := arctan_argument_mem h
  have h3 : 1 + z * Complex.I ≠ 0 := fun h0 => Complex.slitPlane_ne_zero h2 (by rw [h0, zero_div])
  have hm : HasDerivAt (fun w : ℂ => w * Complex.I) Complex.I z := by
    simpa using (hasDerivAt_id z).mul_const Complex.I
  refine ((((hm.const_add 1).fun_div (hm.const_sub 1) h1).clog h2).const_mul
    (-Complex.I / 2)).congr_deriv ?_
  have hf : 1 + z ^ 2 = (1 + z * Complex.I) * (1 - z * Complex.I) := by
    linear_combination z ^ 2 * Complex.I_sq
  rw [hf, show Complex.I * (1 - z * Complex.I) - (1 + z * Complex.I) * -Complex.I = 2 * Complex.I by
    ring]
  generalize 1 + z * Complex.I = A at *
  generalize 1 - z * Complex.I = B at *
  rw [show -Complex.I / 2 * (2 * Complex.I / B ^ 2 / (A / B)) = -(Complex.I * Complex.I) / (A * B) by
    field_simp, Complex.I_mul_I, neg_neg, one_div]

theorem ArctanCalc.offLog (E : Ext ℂ) : ArctanCalc (offLog E) where
  ne _ h := Complex.slitPlane_ne_zero h
  arctan u h := by
    exact hasDerivAt_arctan_complex h
  nhds u h := (by fun_prop : ContinuousAt (fun z : ℂ => 1 + z ^ 2) u).preimage_mem_nhds
    (Complex.isOpen_slitPlane.mem_nhds h)

theorem ExpBase.offLog (E : Ext ℂ) : ExpBase (offLog E) (offLogPower E) where
  rigid F q t hq h := by
    by_cases hF : F ∈ Complex.slitPlane
    · exact .inr ⟨hF, fun p =>
        ⟨.inl hF, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hF) p⟩⟩
    · exact .inl (eventually_const_of_int hq (h.mono fun v hv => (hv.resolve_left hF).2))
  ln_ne F hF h1 := (ExpBase.complex E).ln_ne F (Complex.slitPlane_ne_zero hF) h1

theorem PolyLogCalc.offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex [Heads.polyLog]) :
    PolyLogCalc (offLog E) Heads.complexPolyLog Heads.polyLogPlane :=
  let L := PolyLogCalc.complex hE
  ⟨L.head, L.dom, L.deriv, L.zero, L.one⟩

/-- `PolyLog[s, 1 - z]` is off its cut where `ln(z)` is. -/
theorem one_sub_mem_polyLogPlane {E : Ext ℂ} (z : ℂ) (h : (offLog E).lnDefined z) :
    1 - z ∈ Heads.polyLogPlane := by
  have h : z ∈ Complex.slitPlane := h
  rcases Complex.mem_slitPlane_iff.1 h with h | h
  · exact .inr (by simpa using h)
  · exact .inl (by simpa using h)

/-! ### Which arguments of logarithms vary

For `cutThin_within`: the arguments of the logarithms in RUBI's rules have a nonzero derivative. -/

variable {t : ℂ}

theorem powDefined_of_definedF {env : String → ℂ} {x n : String} (a : Expr) (hn : n ≠ x)
    (h : ∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
      (Function.update env x v) (.pow a (.var n))) :
    ∀ᶠ v in 𝓝 t, evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env x v) a ∈ Complex.slitPlane ∨
      (evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env x v) a ≠ 0 ∧ ∃ k : ℤ, env n = k) :=
  h.mono fun v hv => by
    have h1 := hv.2.2.resolve_left (by simp [Expr.closed])
    simpa [evalF, hn, PowerExt.complexWith] using h1

/-- Where `1/u` is defined, `u` is not zero. -/
theorem ne_zero_of_definedF_inv {env : String → ℂ} {x : String} (a : Expr)
    (h : ∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
      (Function.update env x v) (.pow a (.int (-1)))) :
    ∀ᶠ v in 𝓝 t, evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env x v) a ≠ 0 :=
  h.mono fun v hv => by
    have := hv.2.2
    simp [evalF] at this
    exact (PowerCalc.complexWith E).ne_of_closed_neg_one this

/-- `c x^n`. -/
theorem varies_mul_pow {env : String → ℂ} {x c n : String} (hcx : c ≠ x) (hnx : n ≠ x)
    (hc : env c ≠ 0) (hn : env n ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
      (Function.update env x v) (.pow (.var x) (.var n))) :
    Varies t fun v => evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
      (Function.update env x v) (.app2 .mul (.var c) (.pow (.var x) (.var n))) :=
  (((Varies.var t).pow hn (by simpa [evalF] using powDefined_of_definedF _ hnx h)).const_mul hc).congr fun v => by
    simp [evalF, hcx, hnx, PowerExt.complexWith]

/-- `CutThin` for a rule whose only branch cut is that of `ln(c x^n)`. -/
theorem cutThin_mul_pow {cs : List Cond} {F : Expr} {x c n : String} (hcx : c ≠ x) (hnx : n ≠ x)
    (hc : .ne (.var c) (.int 0) ∈ cs) (hn : .ne (.var n) (.int 0) ∈ cs)
    (hw : Within (.app2 .mul (.var c) (.pow (.var x) (.var n))) F = true)
    (hw' : Within (.pow (.var x) (.var n)) F = true) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F
      [.app2 .mul (.var c) (.pow (.var x) (.var n))] :=
  cutThin_within (by simpa using hw) fun env hcs t hF e he => by
    obtain rfl := List.mem_singleton.1 he
    have h1 := hcs _ hc
    have h2 := hcs _ hn
    simp only [CondF, DefinedF, evalF, Int.cast_zero, true_and] at h1 h2
    exact varies_mul_pow hcx hnx h1 h2 (hF _ hw')

end OSR.Toolkit
