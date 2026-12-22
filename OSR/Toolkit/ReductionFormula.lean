module

public import OSR.Toolkit.LinearCombination
public import OSR.FractionalPower.InverseFunctions
public meta import Lean.Elab.Term
public meta import Lean.Meta.WHNF

@[expose] public section

/-!
# Results with boundary terms and integrals

The result of a reduction formula is `B + K₁ I₁ + K₂ I₂ + …`: a boundary term `B` in the variable
and a linear combination of integrals with constant coefficients.  `derivE` differentiates such a
result as an expression; an integral `Iᵢ` becomes the name `Iᵢ` again, which then stands for the
integrand.  So the rule holds if, wherever the integrand is defined, the new integrands and the
result are defined and the differentiated result equals the integrand (`Laws.reduction`).

Logarithms and inverse functions are differentiated where they have a derivative (`FnDeriv`).  Over
ℂ, `ln` and `arctan` are defined on their branch cuts and have no derivative there, so rules that
differentiate them are proved over ℝ only.  `Laws.reduction_exp` allows the variable in exponents.

A function metavariable `u(x)` has the derivative `calculus1#diff[u, x]`, where it has one.  A
binder head such as `rubi1#PolynomialRemainder` can stand in a result if its value does not depend
on the variable (`Smooth`).
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `e` mentions no integral. -/
def holeFree (holes : List String) (e : Expr) : Bool := e.varList.all fun n => !holes.contains n

/-- A sum, without a summand `0`. -/
def mkAdd (a b : Expr) : Expr :=
  if a = .int 0 then b else if b = .int 0 then a else .app2 .add a b

/-- A product, without a factor `1`, and `0` if a factor is `0`. -/
def mkMul (a b : Expr) : Expr :=
  if a = .int 0 then .int 0 else if b = .int 0 then .int 0
  else if a = .int 1 then b else if b = .int 1 then a else .app2 .mul a b

/-- An integer power, without the exponents `0` and `1`. -/
def mkPow (a : Expr) (z : ℤ) : Expr :=
  if z = 0 then .int 1 else if z = 1 then a else .pow a (.int z)

/-- The derivative of the outer function at `a`. -/
def derivFn (a : Expr) : Op1 → Option Expr
  | .sin => some (.app1 .cos a)
  | .cos => some (.app1 .neg (.app1 .sin a))
  | .exp => some (.app1 .exp a)
  | .sinh => some (.app1 .cosh a)
  | .cosh => some (.app1 .sinh a)
  | .tan => some (.app2 .add (.int 1) (.pow (.app1 .tan a) (.int 2)))
  | .cot => some (.app1 .neg (.app2 .add (.int 1) (.pow (.app1 .cot a) (.int 2))))
  | .sec => some (.app2 .mul (.app1 .sec a) (.app1 .tan a))
  | .csc => some (.app1 .neg (.app2 .mul (.app1 .csc a) (.app1 .cot a)))
  | .tanh => some (.app2 .add (.int 1) (.app1 .neg (.pow (.app1 .tanh a) (.int 2))))
  | .coth => some (.app2 .add (.int 1) (.app1 .neg (.pow (.app1 .coth a) (.int 2))))
  | .sech => some (.app1 .neg (.app2 .mul (.app1 .sech a) (.app1 .tanh a)))
  | .csch => some (.app1 .neg (.app2 .mul (.app1 .csch a) (.app1 .coth a)))
  | .ln => some (.pow a (.int (-1)))
  | .arctan => some (.pow (.app2 .add (.int 1) (.pow a (.int 2))) (.int (-1)))
  | .arctanh => some (.pow (.app2 .add (.int 1) (.app1 .neg (.pow a (.int 2)))) (.int (-1)))
  | .arcsin => some (.pow (.app2 .root
      (.app2 .add (.int 1) (.app1 .neg (.pow a (.int 2)))) (.int 2)) (.int (-1)))
  | .arccos => some (.app1 .neg (.pow (.app2 .root
      (.app2 .add (.int 1) (.app1 .neg (.pow a (.int 2)))) (.int 2)) (.int (-1))))
  | .arcsinh => some (.pow (.app2 .root
      (.app2 .add (.int 1) (.pow a (.int 2))) (.int 2)) (.int (-1)))
  | .arccosh => some (.app2 .mul
      (.pow (.app2 .root (.app2 .add (.int (-1)) a) (.int 2)) (.int (-1)))
      (.pow (.app2 .root (.app2 .add (.int 1) a) (.int 2)) (.int (-1))))
  | _ => none

/-- The derivative of `e` with respect to `x`.  An integral must occur linearly with a constant
coefficient, and its derivative is written with its own name. -/
def derivE (x : String) (holes : List String) : Expr → Option Expr
  | .var n => some (if n = x then .int 1 else if holes.contains n then .var n else .int 0)
  | .int _ => some (.int 0)
  | .const _ => some (.int 0)
  | .app1 .neg a => (derivE x holes a).map fun a' => if a' = .int 0 then .int 0 else .app1 .neg a'
  | .app1 o a => if constIn x holes a then some (.int 0) else
      if holeFree holes a then
        (derivE x holes a).bind fun a' => (derivFn a o).map fun d => mkMul d a'
      else none
  | .app2 .add a b => (derivE x holes a).bind fun a' => (derivE x holes b).map fun b' => mkAdd a' b'
  | .app2 .mul a b =>
      if constIn x holes a then (derivE x holes b).map fun b' => mkMul a b'
      else if constIn x holes b then (derivE x holes a).map fun a' => mkMul a' b
      else if holeFree holes a && holeFree holes b then
        (derivE x holes a).bind fun a' => (derivE x holes b).map fun b' =>
          mkAdd (mkMul a' b) (mkMul a b')
      else none
  | .app2 .root a b => if constIn x holes a && constIn x holes b then some (.int 0) else
      if b = .int 2 ∧ holeFree holes a = true then (derivE x holes a).map fun a' =>
        mkMul (.app2 .mul (.pow (.int 2) (.int (-1))) (.app2 .mul (.app2 .root a (.int 2))
          (.pow a (.int (-1))))) a'
      else none
  | .pow a e => if constIn x holes a && constIn x holes e then some (.int 0) else
      if holeFree holes a && constIn x holes e then
        (derivE x holes a).map fun a' => match e with
          | .int z => mkMul (mkMul (.int z) (mkPow a (z - 1))) a'
          | _ => mkMul (.app2 .mul e (.pow a (.app2 .add e (.int (-1))))) a'
      else if constIn x holes a && holeFree holes e then
        (derivE x holes e).map fun e' => mkMul (.app2 .mul (.pow a e) (.app1 .ln a)) e'
      else none
  | .fn f as => if constIn x holes as then some (.int 0) else
      if as = .cons (.var x) .nil ∧ !holes.contains x then
        some (.bind ⟨"calculus1", "diff"⟩ x (.cons (.fn f as) .nil) as)
      else none
  | .bind _ _ bs as => if holeFree holes bs && holeFree holes as then some (.int 0) else none
  | _ => none

section
open Lean Meta Elab Term

/-- The value of a closed `Expr`, with constructors and numerals only. -/
private meta partial def evalExpr (e : Lean.Expr) : MetaM Lean.Expr := do
  if e.isAppOf ``OSR.Expr.var || e.isAppOf ``OSR.Expr.const then return e
  let e ← whnfD e
  if e.isAppOf ``OSR.Expr.var || e.isAppOf ``OSR.Expr.const then return e
  if e.isAppOf ``OSR.Expr.int then
    let z ← whnfD e.appArg!
    match z.getAppFnArgs with
    | (``Int.ofNat, #[n]) =>
      let some n ← getNatValue? (← whnfD n) | throwError "no numeral: {n}"
      return .app e.appFn! (toExpr (n : Int))
    | (``Int.negSucc, #[n]) =>
      let some n ← getNatValue? (← whnfD n) | throwError "no numeral: {n}"
      return .app e.appFn! (toExpr (Int.negSucc n))
    | _ => throwError "no numeral: {z}"
  let args ← e.getAppArgs.mapM fun a => do
    if (← whnfR (← inferType a)).isConstOf ``OSR.Expr then evalExpr a else return a
  return mkAppN e.getAppFn args

/-- `derivative% r` is the derivative of the result of the rule `r`, as a term of constructors. -/
elab "derivative% " r:term:max : term => do
  let r ← elabTerm r (mkConst ``CRule)
  let holes ← mkAppM ``List.map #[← withLocalDeclD `i (← mkAppM ``Prod #[mkConst ``String,
    mkConst ``OSR.Expr]) fun i => do mkLambdaFVars #[i] (← mkAppM ``Prod.fst #[i]),
    ← mkAppM ``CRule.integrals #[r]]
  let d ← whnfD (← mkAppM ``derivE #[mkStrLit "x", holes, ← mkAppM ``CRule.result #[r]])
  unless d.isAppOf ``Option.some do throwError "the result of {r} has no derivative: {d}"
  evalExpr d.appArg!

end

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The function `o` has the derivative of `derivFn` at `u`, and is defined around `u`. For the
functions that are smooth everywhere this says nothing. -/
def FnDeriv (I : Interp 𝕜) (o : Op1) (u : 𝕜) : Prop :=
  match o with
  | .tan => HasDerivAt I.tan (1 + I.tan u ^ 2) u ∧ ∀ᶠ w in 𝓝 u, I.tanDefined w
  | .cot => HasDerivAt (I.fn .cot) (-(1 + I.fn .cot u ^ 2)) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .cot w
  | .sec => HasDerivAt (I.fn .sec) (I.fn .sec u * I.tan u) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .sec w
  | .csc => HasDerivAt (I.fn .csc) (-(I.fn .csc u * I.fn .cot u)) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .csc w
  | .tanh => HasDerivAt (I.fn .tanh) (1 + -I.fn .tanh u ^ 2) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .tanh w
  | .coth => HasDerivAt (I.fn .coth) (1 + -I.fn .coth u ^ 2) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .coth w
  | .sech => HasDerivAt (I.fn .sech) (-(I.fn .sech u * I.fn .tanh u)) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .sech w
  | .csch => HasDerivAt (I.fn .csch) (-(I.fn .csch u * I.fn .coth u)) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .csch w
  | .ln => HasDerivAt I.ln u⁻¹ u ∧ ∀ᶠ w in 𝓝 u, I.lnDefined w
  | .arctan => HasDerivAt I.arctan (1 + u ^ 2)⁻¹ u ∧ ∀ᶠ w in 𝓝 u, I.arctanDefined w
  | .arctanh => HasDerivAt (I.fn .arctanh) (1 + -u ^ 2)⁻¹ u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .arctanh w
  | .arcsin => HasDerivAt (I.fn .arcsin) (I.root (1 + -u ^ 2) 2)⁻¹ u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .arcsin w
  | .arccos => HasDerivAt (I.fn .arccos) (-(I.root (1 + -u ^ 2) 2)⁻¹) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .arccos w
  | .arcsinh => HasDerivAt (I.fn .arcsinh) (I.root (1 + u ^ 2) 2)⁻¹ u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .arcsinh w
  | .arccosh => HasDerivAt (I.fn .arccosh) ((I.root (-1 + u) 2)⁻¹ * (I.root (1 + u) 2)⁻¹) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .arccosh w
  | _ => True

theorem InvCalc.realWith (E : Ext ℝ) : InvCalc (Interp.real.withExt E) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := InvCalc.real
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem InvCalc.complexWith (E : Ext ℂ) : InvCalc (Interp.complex.withExt E) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := InvCalc.complex
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem ArctanCalc.realWith (E : Ext ℝ) : ArctanCalc (Interp.real.withExt E) :=
  ⟨ArctanCalc.real.ne, ArctanCalc.real.arctan, ArctanCalc.real.nhds⟩

namespace FnDeriv

variable {u v : 𝕜}

theorem ln (lc : LogCalc I) (h : I.lnDefined v) (e : v = u) : FnDeriv I .ln u :=
  e ▸ ⟨lc.ln v h, lc.nhds v h⟩

theorem tan (F : FunCalc I) (h : I.tanDefined v) (e : v = u) : FnDeriv I .tan u := by
  subst e
  have h0 := F.tan_ne v h
  refine ⟨?_, ((F.cos v).continuousAt.eventually_ne h0).mono fun w => F.tan_of w⟩
  rw [show I.tan = fun w => I.sin w * (I.cos w)⁻¹ from funext F.tan_eq]
  convert (F.sin v).mul ((F.cos v).inv h0) using 1
  rw [Pi.inv_apply]
  field_simp

theorem cot (F : FunCalc I) (h : I.fnDefined .cot v) (e : v = u) : FnDeriv I .cot u := by
  subst e
  have h0 := F.cot_ne v h
  refine ⟨?_, ((F.sin v).continuousAt.eventually_ne h0).mono fun w => F.cot_of w⟩
  rw [show I.fn .cot = fun w => I.cos w * (I.sin w)⁻¹ from funext F.cot_eq]
  convert (F.cos v).mul ((F.sin v).inv h0) using 1
  rw [Pi.inv_apply]
  field_simp
  ring

theorem sec (F : FunCalc I) (h : I.fnDefined .sec v) (e : v = u) : FnDeriv I .sec u := by
  subst e
  have h0 := F.sec_ne v h
  refine ⟨?_, ((F.cos v).continuousAt.eventually_ne h0).mono fun w => F.sec_of w⟩
  rw [show I.fn .sec = fun w => (I.cos w)⁻¹ from funext F.sec_eq]
  convert (F.cos v).inv h0 using 1
  rw [F.tan_eq]
  field_simp

theorem csc (F : FunCalc I) (h : I.fnDefined .csc v) (e : v = u) : FnDeriv I .csc u := by
  subst e
  have h0 := F.csc_ne v h
  refine ⟨?_, ((F.sin v).continuousAt.eventually_ne h0).mono fun w => F.csc_of w⟩
  rw [show I.fn .csc = fun w => (I.sin w)⁻¹ from funext F.csc_eq]
  convert (F.sin v).inv h0 using 1
  rw [F.cot_eq]
  field_simp

theorem tanh (F : FunCalc I) (h : I.fnDefined .tanh v) (e : v = u) : FnDeriv I .tanh u := by
  subst e
  have h0 := F.tanh_ne v h
  refine ⟨?_, ((F.cosh v).continuousAt.eventually_ne h0).mono fun w => F.tanh_of w⟩
  rw [show I.fn .tanh = fun w => I.fn .sinh w * (I.fn .cosh w)⁻¹ from funext F.tanh_eq]
  convert (F.sinh v).mul ((F.cosh v).inv h0) using 1
  rw [Pi.inv_apply]
  field_simp

theorem coth (F : FunCalc I) (h : I.fnDefined .coth v) (e : v = u) : FnDeriv I .coth u := by
  subst e
  have h0 := F.coth_ne v h
  refine ⟨?_, ((F.sinh v).continuousAt.eventually_ne h0).mono fun w => F.coth_of w⟩
  rw [show I.fn .coth = fun w => I.fn .cosh w * (I.fn .sinh w)⁻¹ from funext F.coth_eq]
  convert (F.cosh v).mul ((F.sinh v).inv h0) using 1
  rw [Pi.inv_apply]
  field_simp

theorem sech (F : FunCalc I) (h : I.fnDefined .sech v) (e : v = u) : FnDeriv I .sech u := by
  subst e
  have h0 := F.sech_ne v h
  refine ⟨?_, ((F.cosh v).continuousAt.eventually_ne h0).mono fun w => F.sech_of w⟩
  rw [show I.fn .sech = fun w => (I.fn .cosh w)⁻¹ from funext F.sech_eq]
  convert (F.cosh v).inv h0 using 1
  rw [F.tanh_eq]
  field_simp

theorem csch (F : FunCalc I) (h : I.fnDefined .csch v) (e : v = u) : FnDeriv I .csch u := by
  subst e
  have h0 := F.csch_ne v h
  refine ⟨?_, ((F.sinh v).continuousAt.eventually_ne h0).mono fun w => F.csch_of w⟩
  rw [show I.fn .csch = fun w => (I.fn .sinh w)⁻¹ from funext F.csch_eq]
  convert (F.sinh v).inv h0 using 1
  rw [F.coth_eq]
  field_simp

theorem arctan (ac : ArctanCalc I) (h : I.arctanDefined v) (e : v = u) : FnDeriv I .arctan u :=
  e ▸ ⟨ac.arctan v h, ac.nhds v h⟩

theorem arctanh (ic : InvCalc I) (h : I.fnDefined .arctanh v) (e : v = u) :
    FnDeriv I .arctanh u :=
  e ▸ ⟨ic.arctanh_at v h, ic.arctanh_nhds v h⟩

theorem arcsin (ic : InvCalc I) (h : I.fnDefined .arcsin v) (h0 : 1 - v ^ 2 ≠ 0) (e : v = u) :
    FnDeriv I .arcsin u :=
  e ▸ ⟨by simpa only [sub_eq_add_neg] using ic.arcsin v h h0, ic.arcsin_nhds v h h0⟩

theorem arccos (ic : InvCalc I) (h : I.fnDefined .arccos v) (h0 : 1 - v ^ 2 ≠ 0) (e : v = u) :
    FnDeriv I .arccos u :=
  e ▸ ⟨by simpa only [sub_eq_add_neg] using ic.arccos v ((ic.arccos_iff v).1 h) h0,
    (ic.arcsin_nhds v ((ic.arccos_iff v).1 h) h0).mono fun w => (ic.arccos_iff w).2⟩

theorem arcsinh (ic : InvCalc I) (h : I.fnDefined .arcsinh v) (e : v = u) :
    FnDeriv I .arcsinh u :=
  e ▸ ⟨ic.arcsinh v h, ic.arcsinh_nhds v h⟩

theorem arccosh (hc : CoshCalc I) (h : I.fnDefined .arccosh v) (h0 : -1 + v ≠ 0) (e : v = u) :
    FnDeriv I .arccosh u :=
  e ▸ ⟨hc.arccosh v h h0, hc.nhds v h h0⟩

end FnDeriv

/-- Each square root that is differentiated has a radicand that is not zero, and each logarithm
and inverse function that is differentiated has a derivative. -/
def Smooth (I : Interp 𝕜) (P : PowerExt I) (x : String) (ρ : String → 𝕜) : Expr → Prop
  | .app1 .tan a => Smooth I P x ρ a ∧ (x ∈ a.varList → FnDeriv I .tan (val I P ρ a))
  | .app1 .cot a => Smooth I P x ρ a ∧ (x ∈ a.varList → FnDeriv I .cot (val I P ρ a))
  | .app1 .sec a => Smooth I P x ρ a ∧ (x ∈ a.varList → FnDeriv I .sec (val I P ρ a))
  | .app1 .csc a => Smooth I P x ρ a ∧ (x ∈ a.varList → FnDeriv I .csc (val I P ρ a))
  | .app1 .tanh a => Smooth I P x ρ a ∧ (x ∈ a.varList → FnDeriv I .tanh (val I P ρ a))
  | .app1 .coth a => Smooth I P x ρ a ∧ (x ∈ a.varList → FnDeriv I .coth (val I P ρ a))
  | .app1 .sech a => Smooth I P x ρ a ∧ (x ∈ a.varList → FnDeriv I .sech (val I P ρ a))
  | .app1 .csch a => Smooth I P x ρ a ∧ (x ∈ a.varList → FnDeriv I .csch (val I P ρ a))
  | .app1 .ln a => Smooth I P x ρ a ∧ (x ∈ a.varList → FnDeriv I .ln (val I P ρ a))
  | .app1 .arctan a => Smooth I P x ρ a ∧ (x ∈ a.varList → FnDeriv I .arctan (val I P ρ a))
  | .app1 .arctanh a => Smooth I P x ρ a ∧ (x ∈ a.varList → FnDeriv I .arctanh (val I P ρ a))
  | .app1 .arcsin a => Smooth I P x ρ a ∧ (x ∈ a.varList → FnDeriv I .arcsin (val I P ρ a))
  | .app1 .arccos a => Smooth I P x ρ a ∧ (x ∈ a.varList → FnDeriv I .arccos (val I P ρ a))
  | .app1 .arcsinh a => Smooth I P x ρ a ∧ (x ∈ a.varList → FnDeriv I .arcsinh (val I P ρ a))
  | .app1 .arccosh a => Smooth I P x ρ a ∧ (x ∈ a.varList → FnDeriv I .arccosh (val I P ρ a))
  | .app1 _ a => Smooth I P x ρ a
  | .app2 .root a _ => Smooth I P x ρ a ∧ (x ∈ a.varList → val I P ρ a ≠ 0)
  | .app2 _ a b => Smooth I P x ρ a ∧ Smooth I P x ρ b
  | .pow a _ => Smooth I P x ρ a
  | .fn f as => x ∈ as.varList →
      HasDerivAt (fun v => I.ext.fn f [v])
        (evalF I P ρ (.bind ⟨"calculus1", "diff"⟩ x (.cons (.fn f as) .nil) as)) (ρ x) ∧
      ∀ᶠ v in 𝓝 (ρ x), I.ext.fnDefined f [v]
  | .bind s y bs as => ∀ v, val I P (Function.update ρ x v) (.bind s y bs as) =
        val I P ρ (.bind s y bs as) ∧
      (Dom I P (Function.update ρ x v) (.bind s y bs as) ↔ Dom I P ρ (.bind s y bs as))
  | _ => True

/-- `x` is in no exponent. -/
def constExps (x : String) : Expr → Bool
  | .app1 _ a => constExps x a
  | .app2 _ a b => constExps x a && constExps x b
  | .pow a e => constExps x a && !e.varList.contains x
  | _ => true

/-- Each exponent with the variable belongs to a base that has a logarithm and all powers. -/
def ExpSmooth (I : Interp 𝕜) (P : PowerExt I) (x : String) (ρ : String → 𝕜) : Expr → Prop
  | .app1 _ a => ExpSmooth I P x ρ a
  | .app2 _ a b => ExpSmooth I P x ρ a ∧ ExpSmooth I P x ρ b
  | .pow a e => ExpSmooth I P x ρ a ∧ (x ∈ e.varList → Smooth I P x ρ e ∧ constExps x e = true ∧
      I.lnDefined (val I P ρ a) ∧ ∀ p, P.powDefined (val I P ρ a) p)
  | _ => True

theorem ExpSmooth.of_const {x : String} {ρ : String → 𝕜} :
    ∀ e : Expr, constExps x e = true → ExpSmooth I P x ρ e
  | .app1 _ a, h => ExpSmooth.of_const a h
  | .app2 _ a b, h => by
    simp only [constExps, Bool.and_eq_true] at h
    exact ⟨ExpSmooth.of_const a h.1, ExpSmooth.of_const b h.2⟩
  | .pow a e, h => by
    simp only [constExps, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact ⟨ExpSmooth.of_const a h.1, fun hx => absurd hx h.2⟩
  | .var _, _ | .int _, _ | .const _, _ | .nil, _ => trivial
  | .cons _ _, _ | .head _ _, _ | .fn _ _, _ => trivial
  | .bind _ _ _ _, _ => trivial

variable {ρ : String → 𝕜}

theorem val_mkAdd (a b : Expr) : val I P ρ (mkAdd a b) = val I P ρ a + val I P ρ b := by
  unfold mkAdd; split_ifs with h h' <;> simp_all [val]

theorem val_mkMul (a b : Expr) : val I P ρ (mkMul a b) = val I P ρ a * val I P ρ b := by
  unfold mkMul; split_ifs <;> simp_all [val]

theorem val_mkPow (a : Expr) (z : ℤ) : val I P ρ (mkPow a z) = val I P ρ a ^ z := by
  unfold mkPow; split_ifs <;> simp_all [val]

/-- What the proofs use about the order: a sum of differences `b - a` with `a < b`, not all with the
coefficient `0`, and a natural number is not zero. -/
structure OrderLaws (I : Interp 𝕜) : Prop where
  combination : ∀ (a b a' b' : 𝕜) (i j k : ℕ), 0 < i → I.lt a b → I.lt a' b' →
    i * (b - a) + j * (b' - a') + k ≠ 0

theorem OrderLaws.real : OrderLaws Interp.real where
  combination a b a' b' i j k hi h h' := by
    have h : 0 < b - a := sub_pos.2 h
    have h' : 0 < b' - a' := sub_pos.2 h'
    have hi : (0 : ℝ) < i := by exact_mod_cast hi
    positivity

theorem OrderLaws.complex : OrderLaws Interp.complex where
  combination a b a' b' i j k hi h h' h0 := by
    have h1 := OrderLaws.real.combination a.re b.re a'.re b'.re i j k hi h.2.2 h'.2.2
    exact h1 (by simpa using congrArg Complex.re h0)

theorem OrderLaws.realWith (E : Ext ℝ) : OrderLaws (Interp.real.withExt E) :=
  ⟨OrderLaws.real.combination⟩

theorem OrderLaws.complexWith (E : Ext ℂ) : OrderLaws (Interp.complex.withExt E) :=
  ⟨OrderLaws.complex.combination⟩

/-- A square root that is defined around a zero of its radicand has a double zero there: the
discriminant of a quadratic radicand is zero. -/
structure RootEdge (I : Interp 𝕜) : Prop where
  quadratic : ∀ (a b c t : 𝕜), (∀ᶠ v in 𝓝 t, I.rootDefined (a + b * v + c * v ^ 2) 2) →
    b ^ 2 - 4 * a * c ≠ 0 → a + b * t + c * t ^ 2 ≠ 0

private theorem rootEdge_deriv {b a c t : 𝕜} (h : b ^ 2 - 4 * a * c ≠ 0)
    (h0 : a + b * t + c * t ^ 2 = 0) : b + 2 * c * t ≠ 0 :=
  fun h1 => h (by linear_combination (b + 2 * c * t) * h1 - 4 * c * h0)

theorem RootEdge.real : RootEdge Interp.real where
  quadratic a b c t h hd h0 := by
    have hq : HasDerivAt (fun v : ℝ => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
      have := ((hasDerivAt_id' t).const_mul b).const_add a |>.add
        (((hasDerivAt_id' t).fun_pow 2).const_mul c)
      exact this.congr_deriv (by push_cast; ring)
    have hm : IsLocalMin (fun v : ℝ => a + b * v + c * v ^ 2) t := by
      filter_upwards [h] with v hv
      rw [h0]
      exact hv.2
    exact rootEdge_deriv hd h0 (hm.hasDerivAt_eq_zero hq)

theorem RootEdge.complex : RootEdge Interp.complex where
  quadratic a b c t h hd h0 := by
    have hq : HasStrictDerivAt (fun v : ℂ => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
      have := ((hasStrictDerivAt_id t).const_mul b).const_add a |>.add
        (((hasStrictDerivAt_id t).fun_pow 2).const_mul c)
      exact this.congr_deriv (by simp; ring)
    have hm := hq.map_nhds_eq (rootEdge_deriv hd h0)
    rw [h0] at hm
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), Interp.complex.rootDefined w 2 := by
      rw [← hm]
      exact h
    have h2 : Tendsto (fun r : ℝ => ((-r : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun r : ℝ => ((-r : ℝ) : ℂ)) (𝓝 0) (𝓝 ((-0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.comp continuous_neg).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr, hr0⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
    have hr0 : 0 < r := hr0
    rcases hr.2 with h3 | h3
    · rcases h3 with h3 | h3
      · simp only [Complex.ofReal_re] at h3; linarith
      · simp at h3
    · have h3 : ((-r : ℝ) : ℂ) = 0 := h3
      rw [Complex.ofReal_eq_zero] at h3
      linarith

theorem RootEdge.realWith (E : Ext ℝ) : RootEdge (Interp.real.withExt E) :=
  ⟨RootEdge.real.quadratic⟩

theorem RootEdge.complexWith (E : Ext ℂ) : RootEdge (Interp.complex.withExt E) :=
  ⟨RootEdge.complex.quadratic⟩

/-- Use a relation `r = s`, for instance the square of a root, with a coefficient `c`. -/
theorem eq_of_relation {a b r s : 𝕜} (c : 𝕜) (h : r = s) (e : a = b + c * (r - s)) : a = b := by
  rw [e, h, sub_self, mul_zero, add_zero]

namespace Laws

/-- A power with an exponent that does not change. -/
theorem deriv_pow (L : Laws I P) {f : 𝕜 → 𝕜} {f' t p : 𝕜} (hf : HasDerivAt f f' t)
    (h : (∃ n : ℤ, p = n ∧ (n < 0 → f t ≠ 0)) ∨ P.powDefined (f t) p) :
    HasDerivAt (fun v => P.pow (f v) p) (p * P.pow (f t) (p + -1) * f') t := by
  rcases h with ⟨n, rfl, h⟩ | h
  · have e : ((n : 𝕜) + -1) = ((n - 1 : ℤ) : 𝕜) := by push_cast; ring
    simp only [L.pow.pow_int, e]
    exact (hasDerivAt_zpow n (f t) (by by_cases hn : 0 ≤ n
                                       · exact Or.inr hn
                                       · exact Or.inl (h (by omega)))).comp t hf
  · simpa [sub_eq_add_neg] using L.pow.hasDerivAt_comp h hf

theorem near_pow (L : Laws I P) {f : 𝕜 → 𝕜} {f' t p : 𝕜} {c : Prop} (hf : HasDerivAt f f' t)
    (h : (c ∧ ∃ n : ℤ, p = n ∧ (n < 0 → f t ≠ 0)) ∨ P.powDefined (f t) p) :
    ∀ᶠ v in 𝓝 t, (c ∧ ∃ n : ℤ, p = n ∧ (n < 0 → f v ≠ 0)) ∨ P.powDefined (f v) p := by
  rcases h with ⟨hc, n, rfl, h⟩ | h
  · by_cases hn : n < 0
    · filter_upwards [hf.continuousAt.eventually_ne (h hn)] with v hv
      exact Or.inl ⟨hc, n, rfl, fun _ => hv⟩
    · exact Eventually.of_forall fun v => Or.inl ⟨hc, n, rfl, fun h => absurd h hn⟩
  · exact (hf.continuousAt.eventually (L.pow.defined_nhds _ _ h)).mono fun v hv => Or.inr hv

theorem root_half (L : Laws I P) [CharZero 𝕜] {u : 𝕜} (h : P.powDefined u 2⁻¹) :
    I.rootDefined u 2 := L.root_of_half u 2⁻¹ 1 h (by norm_num)

theorem deriv_root (L : Laws I P) [CharZero 𝕜] {f : 𝕜 → 𝕜} {f' t : 𝕜} (hf : HasDerivAt f f' t)
    (h : I.rootDefined (f t) 2) (h0 : f t ≠ 0) :
    HasDerivAt (fun v => I.root (f v) 2) (2⁻¹ * (I.root (f t) 2 * (f t)⁻¹) * f') t ∧
      ∀ᶠ v in 𝓝 t, I.rootDefined (f v) 2 := by
  have hp := L.root_pow (f t) 2⁻¹ h h0
  refine ⟨?_, (hf.continuousAt.eventually (L.pow.defined_nhds _ _ hp)).mono fun v => L.root_half⟩
  have := L.deriv_pow hf (Or.inr hp)
  rw [show P.pow (f t) (2⁻¹ + -1) = I.root (f t) 2 * (f t)⁻¹ by
    simpa [L.pow_half _ h0] using L.pow.pow_add_int (f t) 2⁻¹ (-1) h0] at this
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually_ne h0] with v hv using (L.pow_half _ hv).symm

variable {holes : List String}

theorem val_congr (L : Laws I P) {ρ ρ' : String → 𝕜} (e : Expr)
    (h : ∀ n ∈ e.varList, ρ n = ρ' n) :
    val I P ρ e = val I P ρ' e ∧ (Dom I P ρ e ↔ Dom I P ρ' e) := by
  rw [← (L.read ρ e).1, ← (L.read ρ' e).1, ← (L.read ρ e).2, ← (L.read ρ' e).2]
  exact ⟨evalF_congr I P e h, definedF_congr I P e h⟩

/-- `derivE` is the derivative, and near `t` the result stays defined. -/
theorem derivE_spec (L : Laws I P) [CharZero 𝕜] (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (t : 𝕜)
    (hx : ρ "x" = t) (hc : ∀ n, n ≠ "x" → n ∉ holes → ρ n = env n)
    (hΦ : ∀ h ∈ holes, HasDerivAt (Φ h) (ρ h) t) :
    ∀ G G' : Expr, derivE "x" holes G = some G' → Dom I P ρ G → Smooth I P "x" ρ G →
      ExpSmooth I P "x" ρ G →
      HasDerivAt (fun v => val I P (recEnv env holes Φ "x" v) G) (val I P ρ G') t ∧
        ∀ᶠ v in 𝓝 t, Dom I P (recEnv env holes Φ "x" v) G := by
  have const : ∀ K : Expr, constIn "x" holes K = true → ∀ v,
      val I P (recEnv env holes Φ "x" v) K = val I P ρ K ∧
        (Dom I P (recEnv env holes Φ "x" v) K ↔ Dom I P ρ K) := by
    intro K hK v
    refine L.val_congr K fun n hn => ?_
    have h := List.all_eq_true.1 hK n hn
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    simp [recEnv, Function.update_of_ne h.1, h.2, hc n h.1 h.2]
  have free : ∀ K : Expr, holeFree holes K = true →
      val I P (recEnv env holes Φ "x" t) K = val I P ρ K := by
    intro K hK
    refine (L.val_congr K fun n hn => ?_).1
    have h := List.all_eq_true.1 hK n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    by_cases hn : n = "x"
    · subst hn; simp [recEnv, hx]
    · simp [recEnv, Function.update_of_ne hn, h, hc n hn h]
  have const' : ∀ K : Expr, constIn "x" holes K = true → Dom I P ρ K →
      HasDerivAt (fun v => val I P (recEnv env holes Φ "x" v) K) (val I P ρ (.int 0)) t ∧
        ∀ᶠ v in 𝓝 t, Dom I P (recEnv env holes Φ "x" v) K := by
    intro K hK hD
    refine ⟨?_, Eventually.of_forall fun v => (const K hK v).2.2 hD⟩
    simp only [fun v => (const K hK v).1, val, Int.cast_zero]
    exact hasDerivAt_const _ _
  intro G
  induction G with
  | var n =>
    intro G' h _ _ _
    refine ⟨?_, Eventually.of_forall fun v => by simp [Dom]⟩
    simp only [derivE, Option.some.injEq, List.contains_eq_mem, decide_eq_true_eq] at h
    subst h
    by_cases hn : n = "x"
    · subst hn
      simpa [val, recEnv] using hasDerivAt_id' t
    · by_cases hn' : n ∈ holes
      · simpa [val, recEnv, hn, hn', Function.update_of_ne hn] using hΦ n hn'
      · simpa [val, recEnv, hn, hn', Function.update_of_ne hn] using hasDerivAt_const t (env n)
  | int n =>
    intro G' h _ _ _
    simp only [derivE, Option.some.injEq] at h
    subst h
    exact const' _ (by simp [constIn, Expr.varList]) (by simp [Dom])
  | const c =>
    intro G' h _ _ _
    simp only [derivE, Option.some.injEq] at h
    subst h
    exact const' _ (by simp [constIn, Expr.varList]) (by simp [Dom])
  | app1 o a ih =>
    intro G' h hD hS hE
    by_cases ho : o = .neg
    · subst ho
      simp only [derivE, Option.map_eq_some_iff] at h
      obtain ⟨a', ha, rfl⟩ := h
      obtain ⟨h1, h2⟩ := ih a' ha hD hS hE
      refine ⟨?_, h2⟩
      have e : val I P ρ (if a' = .int 0 then .int 0 else .app1 .neg a') = -val I P ρ a' := by
        split_ifs with h0 <;> simp [h0, val]
      rw [e]
      exact h1.fun_neg
    · have h' : (if constIn "x" holes a then some (.int 0) else
          if holeFree holes a then
            (derivE "x" holes a).bind fun a' => (derivFn a o).map fun d => mkMul d a'
          else none) = some G' := by
        rw [← h]; cases o <;> first | rfl | exact absurd rfl ho
      split_ifs at h' with hK hf
      · obtain rfl := Option.some_injective _ h'
        exact const' _ (by simpa [constIn, Expr.varList] using hK) hD
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h'
        obtain ⟨a', ha, d, hd, rfl⟩ := h'
        have hDa : Dom I P ρ a := by
          cases o <;> simp only [derivFn, reduceCtorEq] at hd <;>
            first | exact hD | exact hD.1
        have hSa : Smooth I P "x" ρ a := by
          cases o <;> first | exact hS | exact hS.1
        obtain ⟨h1, h2⟩ := ih a' ha hDa hSa hE
        have hv := free a hf
        have hxa : "x" ∈ a.varList := by
          by_contra hxa
          refine hK (List.all_eq_true.2 fun n hn => ?_)
          simp only [Bool.and_eq_true, bne_iff_ne]
          exact ⟨fun h => hxa (h ▸ hn), List.all_eq_true.1 hf n hn⟩
        have near : ∀ {q : 𝕜 → Prop}, (∀ᶠ w in 𝓝 (val I P ρ a), q w) →
            ∀ᶠ v in 𝓝 t, q (val I P (recEnv env holes Φ "x" v) a) := fun hq =>
          h1.continuousAt.eventually (by beta_reduce; rw [hv]; exact hq)
        have arc : ∀ {f : 𝕜 → 𝕜} {d : 𝕜}, HasDerivAt f d (val I P ρ a) →
            HasDerivAt (fun v => f (val I P (recEnv env holes Φ "x" v) a)) (d * val I P ρ a') t :=
          fun hf => (hv ▸ hf : HasDerivAt _ _ (val I P (recEnv env holes Φ "x" t) a)).comp t h1
        rw [val_mkMul]
        cases o <;> simp only [derivFn, reduceCtorEq, Option.some.injEq] at hd <;> subst hd
        all_goals first
          | exact ⟨arc (L.fn.sin _), h2⟩
          | exact ⟨arc (L.fn.cos _), h2⟩
          | exact ⟨arc (L.fn.exp _), h2⟩
          | exact ⟨arc (L.fn.sinh _), h2.mono fun v hv => ⟨hv, L.sinh_defined _⟩⟩
          | exact ⟨arc (L.fn.cosh _), h2.mono fun v hv => ⟨hv, L.cosh_defined _⟩⟩
          | exact ⟨by simpa [val] using arc (hS.2 hxa).1, h2.and (near (hS.2 hxa).2)⟩
  | app2 o a b iha ihb =>
    intro G' h hD hS hE
    cases o with
    | add =>
      simp only [derivE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      obtain ⟨a1, a2⟩ := iha a' ha hD.1 hS.1 hE.1
      obtain ⟨b1, b2⟩ := ihb b' hb hD.2 hS.2 hE.2
      rw [val_mkAdd]
      exact ⟨by simpa only [val] using a1.fun_add b1, a2.and b2⟩
    | mul =>
      simp only [derivE] at h
      split_ifs at h with hKa hKb hf
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨b', hb, rfl⟩ := h
        obtain ⟨b1, b2⟩ := ihb b' hb hD.2 hS.2 hE.2
        rw [val_mkMul]
        refine ⟨?_, b2.mono fun v hv => ⟨(const a hKa v).2.2 hD.1, hv⟩⟩
        simp only [val, fun v => (const a hKa v).1]
        exact b1.const_mul _
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨a', ha, rfl⟩ := h
        obtain ⟨a1, a2⟩ := iha a' ha hD.1 hS.1 hE.1
        rw [val_mkMul]
        refine ⟨?_, a2.mono fun v hv => ⟨hv, (const b hKb v).2.2 hD.2⟩⟩
        simp only [val, fun v => (const b hKb v).1]
        exact a1.mul_const _
      · simp only [Bool.and_eq_true] at hf
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨a', ha, b', hb, rfl⟩ := h
        obtain ⟨a1, a2⟩ := iha a' ha hD.1 hS.1 hE.1
        obtain ⟨b1, b2⟩ := ihb b' hb hD.2 hS.2 hE.2
        rw [val_mkAdd, val_mkMul, val_mkMul, ← free a hf.1, ← free b hf.2]
        exact ⟨by simpa only [val] using a1.fun_mul b1, a2.and b2⟩
    | root =>
      simp only [derivE] at h
      split_ifs at h with hK hf
      · obtain rfl := Option.some_injective _ h
        refine const' _ ?_ hD
        simp only [Bool.and_eq_true, constIn] at hK
        simp only [constIn, Expr.varList, List.all_append, hK.1, hK.2, Bool.and_self]
      · obtain ⟨rfl, hf⟩ := hf
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨a', ha, rfl⟩ := h
        obtain ⟨a1, a2⟩ := iha a' ha hD.1 hS.1 hE.1
        have hxa : "x" ∈ a.varList := by
          by_contra hxa
          refine hK ?_
          simp only [Bool.and_eq_true]
          refine ⟨List.all_eq_true.2 fun n hn => ?_, by simp [constIn, Expr.varList]⟩
          simp only [Bool.and_eq_true, bne_iff_ne]
          exact ⟨fun h => hxa (h ▸ hn), List.all_eq_true.1 hf n hn⟩
        have hv := free a hf
        have hr : I.rootDefined (val I P ρ a) 2 := by simpa [val] using hD.2.2
        obtain ⟨r1, r2⟩ := L.deriv_root a1 (by rw [hv]; exact hr) (by rw [hv]; exact hS.2 hxa)
        rw [val_mkMul]
        refine ⟨?_, ?_⟩
        · simpa [val, hv] using r1
        · filter_upwards [a2, r2] with v h1 h2
          exact ⟨h1, trivial, by simpa [val] using h2⟩
    | _ => simp [derivE] at h
  | pow a e iha ihe =>
    intro G' h hD hS hE
    simp only [derivE] at h
    split_ifs at h with hK hf hg
    · obtain rfl := Option.some_injective _ h
      refine const' _ ?_ hD
      simp only [Bool.and_eq_true, constIn] at hK
      simp only [constIn, Expr.varList, List.all_append, hK.1, hK.2, Bool.and_self]
    · simp only [Bool.and_eq_true] at hf
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨a', ha, rfl⟩ := h
      have hDa : Dom I P ρ a := by cases e <;> exact hD.1
      obtain ⟨a1, a2⟩ := iha a' ha hDa hS hE.1
      have hv := free a hf.1
      cases e with
      | int z =>
        have hz : z < 0 → val I P ρ a ≠ 0 := hD.2
        refine ⟨?_, ?_⟩
        · simp only [val_mkMul, val_mkPow, val]
          rw [← hv]
          exact (hasDerivAt_zpow z _ (by by_cases hn : 0 ≤ z
                                         · exact Or.inr hn
                                         · exact Or.inl (hv ▸ hz (by omega)))).comp t a1
        · by_cases hn : z < 0
          · filter_upwards [a2, a1.continuousAt.eventually_ne (hv ▸ hz hn)] with v h1 h2
            exact ⟨h1, fun _ => h2⟩
          · exact a2.mono fun v h1 => ⟨h1, fun h => absurd h hn⟩
      | _ =>
        have hp := hD.2.2
        have hDe := hD.2.1
        have he := fun v => const _ hf.2 v
        rw [← hv] at hp
        refine ⟨?_, ?_⟩
        · have := L.deriv_pow a1 (hp.imp And.right id)
          rw [hv] at this
          simp only [val_mkMul]
          refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
          · simp [val]
          · change P.pow _ _ = P.pow _ _
            rw [(he v).1]
        · filter_upwards [a2, L.near_pow a1 hp] with v h1 h2
          exact ⟨h1, (he v).2.2 hDe, by rw [(he v).1]; exact h2⟩
    · simp only [Bool.and_eq_true] at hg
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨e', he, rfl⟩ := h
      have hxe : "x" ∈ e.varList := by
        by_contra hxe
        refine hK ?_
        simp only [Bool.and_eq_true]
        refine ⟨hg.1, List.all_eq_true.2 fun n hn => ?_⟩
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨fun h => hxe (h ▸ hn), List.all_eq_true.1 hg.2 n hn⟩
      obtain ⟨hSe, hCe, hl, hp⟩ := hE.2 hxe
      have hv := free e hg.2
      have ha := fun v => const a hg.1 v
      cases e with
      | int z => simp [Expr.varList] at hxe
      | _ =>
        obtain ⟨e1, e2⟩ := ihe e' he hD.2.1 hSe (ExpSmooth.of_const _ hCe)
        refine ⟨?_, ?_⟩
        · rw [val_mkMul]
          have := (L.alg.const_base (val I P ρ a) (val I P (recEnv env holes Φ "x" t) _) hl).comp
            t e1
          refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
          · rw [hv]; rfl
          · change P.pow _ _ = P.pow _ _
            rw [(ha v).1]
        · filter_upwards [e2] with v h1
          exact ⟨(ha v).2.2 hD.1, h1, Or.inr (by rw [(ha v).1]; exact hp _)⟩
  | fn f as _ =>
    intro G' h hD hS _
    simp only [derivE] at h
    split_ifs at h with hK hf
    · obtain rfl := Option.some_injective _ h
      exact const' _ hK hD
    · obtain rfl := Option.some_injective _ h
      obtain ⟨rfl, -⟩ := hf
      obtain ⟨h1, h2⟩ := hS (by simp [Expr.varList])
      rw [hx] at h1 h2
      refine ⟨?_, h2.mono fun v hv => ?_⟩
      · simpa [val, evalF, evalArgsF, recEnv] using h1
      · simpa [Dom, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv] using hv
  | bind s y bs as _ _ =>
    intro G' h hD hS _
    simp only [derivE] at h
    split_ifs at h with hf
    obtain rfl := Option.some_injective _ h
    simp only [Bool.and_eq_true] at hf
    have key : ∀ v, val I P (recEnv env holes Φ "x" v) (.bind s y bs as) =
          val I P ρ (.bind s y bs as) ∧
        (Dom I P (recEnv env holes Φ "x" v) (.bind s y bs as) ↔ Dom I P ρ (.bind s y bs as)) := by
      intro v
      have h1 := L.val_congr (ρ := recEnv env holes Φ "x" v) (ρ' := Function.update ρ "x" v)
        (.bind s y bs as) fun n hn => ?_
      · exact ⟨h1.1.trans (hS v).1, h1.2.trans (hS v).2⟩
      · have hn' : n ∉ holes := by
          simp only [Expr.varList, List.mem_append, List.mem_filter] at hn
          rcases hn with hn | hn
          · simpa using List.all_eq_true.1 hf.1 n hn.1
          · simpa using List.all_eq_true.1 hf.2 n hn
        by_cases hnx : n = "x"
        · subst hnx; simp [recEnv]
        · simp [recEnv, Function.update_of_ne hnx, hn', hc n hnx hn']
    exact ⟨((hasDerivAt_const t (val I P ρ (.bind s y bs as))).congr_deriv
        (by simp only [val, Int.cast_zero])).congr_of_eventuallyEq
          (Eventually.of_forall fun v => (key v).1), Eventually.of_forall fun v => (key v).2.2 hD⟩
  | _ => intro G' h; simp [derivE] at h

/-- `reduction_near` for results with the variable in an exponent. -/
theorem reduction_exp [CharZero 𝕜] (L : Laws I P) {cs : List Cond} {F G : Expr}
    {ints : List (String × Expr)} (G' : Expr) (hG : derivE "x" (ints.map (·.1)) G = some G')
    (hx : ("x" ∉ ints.map (·.1)))
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
      Dom I P (Function.update env "x" x) F →
      (∀ᶠ v in 𝓝 x, Dom I P (Function.update env "x" v) F) →
        Doms I P (Function.update env "x" x) ints ∧
          (Dom I P (withHoles I P (Function.update env "x" x) (Function.update env "x" x) ints) G ∧
            Smooth I P "x"
              (withHoles I P (Function.update env "x" x) (Function.update env "x" x) ints) G ∧
            ExpSmooth I P "x"
              (withHoles I P (Function.update env "x" x) (Function.update env "x" x) ints) G) ∧
            val I P
              (withHoles I P (Function.update env "x" x) (Function.update env "x" x) ints) G' =
              val I P (Function.update env "x" x) F) :
    AntiderivRecHoldsF I P "x" cs F G ints := by
  intro env hc t hF
  have hc' : ∀ cs : List Cond, (∀ c ∈ cs, CondF I P env c) → Conds I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.cond env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hd : ∀ (ρ : String → 𝕜) (is : List (String × Expr)), Doms I P ρ is →
      ∀ i ∈ is, DefinedF I P ρ i.2 := by
    intro ρ is
    induction is with
    | nil => simp
    | cons i is ih =>
      intro h j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact (L.read _ _).2.2 h.1
      · exact ih h.2 j hj
  have ho : ∀ (ρ : String → 𝕜) (is : List (String × Expr)) (n : String), n ∉ is.map (·.1) →
      withHoles I P ρ ρ is n = ρ n := by
    intro ρ is n
    induction is with
    | nil => intro _; rfl
    | cons i is ih =>
      intro h
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [withHoles, h.1, ite_false, ih h.2]
  have hN : ∀ᶠ v in 𝓝 t, ∀ᶠ w in 𝓝 v, Dom I P (Function.update env "x" w) F :=
    (hF.mono fun v hv => (L.read _ _).2.1 hv).eventually_nhds
  refine ⟨fun i hi => (hF.and hN).mono fun v hv =>
    hd _ _ (h env (hc' cs hc) v ((L.read _ _).2.1 hv.1) hv.2).1 i hi,
    fun Φ hΦ => ?_⟩
  obtain ⟨-, ⟨h1, h2, h4⟩, h3⟩ :=
    h env (hc' cs hc) t ((L.read _ _).2.1 hF.self_of_nhds) hN.self_of_nhds
  have hΦ' : ∀ (is : List (String × Expr)),
      (∀ i ∈ is, HasDerivAt (Φ i.1) (evalF I P (Function.update env "x" t) i.2) t) →
      ∀ n ∈ is.map (·.1), HasDerivAt (Φ n)
        (withHoles I P (Function.update env "x" t) (Function.update env "x" t) is n) t := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
      intro h n hn
      by_cases hni : n = i.1
      · subst hni
        simpa only [withHoles, ite_true, (L.read _ _).1] using h i (by simp)
      · simp only [List.map_cons, List.mem_cons, hni, false_or] at hn
        simpa only [withHoles, hni, ite_false] using ih (fun j hj => h j (by simp [hj])) n hn
  obtain ⟨d1, d2⟩ := L.derivE_spec env Φ t (by rw [ho _ _ _ hx]; simp)
    (fun n hn hn' => by rw [ho _ _ _ hn', Function.update_of_ne hn]) (hΦ' ints hΦ) G G' hG h1 h2 h4
  refine ⟨d2.mono fun v hv => (L.read _ _).2.2 hv, ?_⟩
  rw [(L.read _ _).1, ← h3]
  simpa only [(L.read _ _).1] using d1

/-- `reduction`, where the proof may use that the integrand is defined around the point. -/
theorem reduction_near [CharZero 𝕜] (L : Laws I P) {cs : List Cond} {F G : Expr}
    {ints : List (String × Expr)} (G' : Expr) (hG : derivE "x" (ints.map (·.1)) G = some G')
    (hx : "x" ∉ ints.map (·.1) ∧ constExps "x" G = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
      Dom I P (Function.update env "x" x) F →
      (∀ᶠ v in 𝓝 x, Dom I P (Function.update env "x" v) F) →
        Doms I P (Function.update env "x" x) ints ∧
          (Dom I P (withHoles I P (Function.update env "x" x) (Function.update env "x" x) ints) G ∧
            Smooth I P "x"
              (withHoles I P (Function.update env "x" x) (Function.update env "x" x) ints) G) ∧
            val I P
              (withHoles I P (Function.update env "x" x) (Function.update env "x" x) ints) G' =
              val I P (Function.update env "x" x) F) :
    AntiderivRecHoldsF I P "x" cs F G ints :=
  L.reduction_exp G' hG hx.1 fun env hc x hF hN =>
    have h := h env hc x hF hN
    ⟨h.1, ⟨h.2.1.1, h.2.1.2, ExpSmooth.of_const _ hx.2⟩, h.2.2⟩

/-- **Reduction formulas.**  A rule whose result is a boundary term plus a linear combination of
integrals holds if, wherever the integrand is defined, the new integrands and the result are
defined and the derivative `G'` of the result equals the integrand. -/
theorem reduction [CharZero 𝕜] (L : Laws I P) {cs : List Cond} {F G : Expr}
    {ints : List (String × Expr)} (G' : Expr) (hG : derivE "x" (ints.map (·.1)) G = some G')
    (hx : "x" ∉ ints.map (·.1) ∧ constExps "x" G = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
      Dom I P (Function.update env "x" x) F →
        Doms I P (Function.update env "x" x) ints ∧
          (Dom I P (withHoles I P (Function.update env "x" x) (Function.update env "x" x) ints) G ∧
            Smooth I P "x"
              (withHoles I P (Function.update env "x" x) (Function.update env "x" x) ints) G) ∧
            val I P
              (withHoles I P (Function.update env "x" x) (Function.update env "x" x) ints) G' =
              val I P (Function.update env "x" x) F) :
    AntiderivRecHoldsF I P "x" cs F G ints :=
  L.reduction_near G' hG hx fun env hc x hF _ => h env hc x hF

end Laws

end OSR.Toolkit
