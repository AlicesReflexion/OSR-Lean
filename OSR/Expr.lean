module

public import OSR.Registry

@[expose] public section

/-!
# OSR expressions

A small, explicitly supported expression fragment.  Arity is enforced by the
constructors, and each operator is tied to exactly one OpenMath symbol.  The
same `Expr` value is used to state the Lean theorem (through `OSR.eval`) and
to produce the portable OpenMath JSON (through `Expr.toOMJson`), so the
theorem and the export cannot drift apart.

Unsupported constructs are not representable.  Powers take an expression as
exponent, but are interpreted only where the exponent is an integer (and the
base nonzero if the exponent is negative), which avoids the totalization of
`rpow` and `cpow` and the branch choices of non-integer powers.
-/

namespace OSR

/-- Unary operators of the fragment. -/
inductive Op1 where
  | neg
  | sin
  | cos
  | tan
  | arctan
  | exp
  | ln
  | sinh | cosh | tanh | coth | sech | csch
  | cot | sec | csc
  | arcsin | arccos
  | arcsinh | arccosh | arctanh
  | abs
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Binary operators of the fragment. -/
inductive Op2 where
  | add
  | sub
  | mul
  | div
  /-- `arith1#root`, interpreted for the square root only. -/
  | root
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Named constants of the fragment. -/
inductive Const where
  | pi
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The OpenMath symbol of a unary operator. -/
def Op1.symbol : Op1 → OMSymbol
  | .neg => ⟨"arith1", "unary_minus"⟩
  | .sin => ⟨"transc1", "sin"⟩
  | .cos => ⟨"transc1", "cos"⟩
  | .tan => ⟨"transc1", "tan"⟩
  | .arctan => ⟨"transc1", "arctan"⟩
  | .exp => ⟨"transc1", "exp"⟩
  | .ln => ⟨"transc1", "ln"⟩
  | .sinh => ⟨"transc1", "sinh"⟩
  | .cosh => ⟨"transc1", "cosh"⟩
  | .tanh => ⟨"transc1", "tanh"⟩
  | .coth => ⟨"transc1", "coth"⟩
  | .sech => ⟨"transc1", "sech"⟩
  | .csch => ⟨"transc1", "csch"⟩
  | .cot => ⟨"transc1", "cot"⟩
  | .sec => ⟨"transc1", "sec"⟩
  | .csc => ⟨"transc1", "csc"⟩
  | .arcsin => ⟨"transc1", "arcsin"⟩
  | .arccos => ⟨"transc1", "arccos"⟩
  | .arcsinh => ⟨"transc1", "arcsinh"⟩
  | .arccosh => ⟨"transc1", "arccosh"⟩
  | .arctanh => ⟨"transc1", "arctanh"⟩
  | .abs => ⟨"arith1", "abs"⟩

/-- The OpenMath symbol of a binary operator. -/
def Op2.symbol : Op2 → OMSymbol
  | .add => ⟨"arith1", "plus"⟩
  | .sub => ⟨"arith1", "minus"⟩
  | .mul => ⟨"arith1", "times"⟩
  | .div => ⟨"arith1", "divide"⟩
  | .root => ⟨"arith1", "root"⟩

/-- The OpenMath symbol of a constant. -/
def Const.symbol : Const → OMSymbol
  | .pi => ⟨"nums1", "pi"⟩

/-- The OpenMath symbol used for powers. -/
def powerSymbol : OMSymbol := ⟨"arith1", "power"⟩

/-- Expressions of the supported fragment. -/
inductive Expr where
  /-- A rule variable. -/
  | var (name : String)
  /-- An integer literal. -/
  | int (value : Int)
  /-- A named constant. -/
  | const (c : Const)
  /-- A unary application. -/
  | app1 (op : Op1) (arg : Expr)
  /-- A binary application. -/
  | app2 (op : Op2) (lhs rhs : Expr)
  /-- A power `base ^ exponent`, interpreted only for an integer exponent
  (`arith1#power`). -/
  | pow (base exponent : Expr)
  /-- The empty argument list (core v2).  `nil` and `cons` only occur as the
  arguments of `head`, `fn` and `bind`; they have no value of their own.  A
  list of arguments is an `Expr` rather than a `List Expr` so that `Expr`
  stays a plain inductive type (structural recursion and `induction` keep
  working). -/
  | nil
  /-- An argument followed by further arguments (core v2). -/
  | cons (arg rest : Expr)
  /-- A head whose meaning is given by its own module (`OSR.HeadSem`),
  applied to values (core v2). -/
  | head (s : OMSymbol) (args : Expr)
  /-- A function metavariable applied to values: Rubi's `F_[…]`, or a
  wildcard `u_` that depends on `x` (`fn "u" (args [x])`) (core v2). -/
  | fn (f : String) (args : Expr)
  /-- A head applied to functions of the bound variable `x` (`bodies`) and to
  values (`args`): `PolynomialQuotient[P, Q, x]`, `Coeff[P, x, k]`, `D[u, x]`,
  `Sum` (core v2). -/
  | bind (s : OMSymbol) (x : String) (bodies args : Expr)
  deriving DecidableEq, Repr, Inhabited, BEq

namespace Expr

/-- An argument list `[a, b, …]` as an expression (`cons a (cons b … nil)`). -/
@[reducible] def args : List Expr → Expr
  | [] => .nil
  | a :: as => .cons a (args as)

/-- Variables occurring in an expression, in first-occurrence order.  The
bound variable of a `bind` is not free in its bodies. -/
def vars : Expr → List String
  | .var n => [n]
  | .int _ | .const _ | .nil => []
  | .app1 _ a => a.vars
  | .app2 _ a b => (a.vars ++ b.vars).eraseDups
  | .pow a e => (a.vars ++ e.vars).eraseDups
  | .cons a b => (a.vars ++ b.vars).eraseDups
  | .head _ a => a.vars
  | .fn _ a => a.vars
  | .bind _ x b a => ((b.vars.filter (· != x)) ++ a.vars).eraseDups

/-- OpenMath symbols occurring in an expression, in first-use order. -/
def symbols : Expr → List OMSymbol
  | .var _ | .int _ | .nil => []
  | .const c => [c.symbol]
  | .app1 op a => (op.symbol :: a.symbols).eraseDups
  | .app2 op a b => (op.symbol :: a.symbols ++ b.symbols).eraseDups
  | .pow a e => (powerSymbol :: a.symbols ++ e.symbols).eraseDups
  | .cons a b => (a.symbols ++ b.symbols).eraseDups
  | .head s a => (s :: a.symbols).eraseDups
  | .fn _ a => a.symbols
  | .bind s _ b a => (s :: b.symbols ++ a.symbols).eraseDups

/-- The head symbols (`head`, `bind`) of an expression: the symbols whose
meaning comes from a head module. -/
def headSymbols : Expr → List OMSymbol
  | .var _ | .int _ | .nil | .const _ => []
  | .app1 _ a => a.headSymbols
  | .app2 _ a b | .pow a b | .cons a b => (a.headSymbols ++ b.headSymbols).eraseDups
  | .head s a => (s :: a.headSymbols).eraseDups
  | .fn _ a => a.headSymbols
  | .bind s _ b a => (s :: b.headSymbols ++ a.headSymbols).eraseDups

/-- Whether the expression is in the v1 fragment (none of the core v2
constructors).  The v1 statements (`Holds`, `HoldsF`) are only meaningful for
such expressions; the exporter refuses them for any other rule. -/
def isV1 : Expr → Bool
  | .var _ | .int _ | .const _ => true
  | .app1 _ a => a.isV1
  | .app2 _ a b | .pow a b => a.isV1 && b.isV1
  | .nil | .cons _ _ | .head _ _ | .fn _ _ | .bind _ _ _ _ => false

/-- Whether the expression is an argument list cell (`nil`, `cons`). -/
def isArgList : Expr → Bool
  | .nil | .cons _ _ => true
  | _ => false

mutual
/-- Argument lists occur only as arguments: `nil` and `cons` are not values. -/
def argsWellPlaced : Expr → Bool
  | .var _ | .int _ | .const _ => true
  | .app1 _ a => a.argsWellPlaced && !a.isArgList
  | .app2 _ a b | .pow a b => a.argsWellPlaced && b.argsWellPlaced && !a.isArgList && !b.isArgList
  | .nil | .cons _ _ => false
  | .head _ a | .fn _ a => argListOk a
  | .bind _ _ b a => argListOk b && argListOk a
/-- A well-formed argument list. -/
def argListOk : Expr → Bool
  | .nil => true
  | .cons a b => a.argsWellPlaced && !a.isArgList && argListOk b
  | _ => false
end

/-- Every OpenMath symbol the fragment can emit. -/
@[no_expose] def allSymbols : List OMSymbol :=
  [Op1.neg, .sin, .cos, .tan, .arctan, .exp, .ln, .sinh, .cosh, .tanh, .coth, .sech, .csch,
      .cot, .sec, .csc, .arcsin, .arccos, .arcsinh, .arccosh, .arctanh, .abs].map Op1.symbol ++
  [Op2.add, .sub, .mul, .div, .root].map Op2.symbol ++
  [Const.pi].map Const.symbol ++ [powerSymbol]

/-- Whether the expression is a bare variable. -/
def isVar : Expr → Bool
  | .var _ => true
  | _ => false

open Lean (Json) in
/-- An OpenMath symbol in the OpenMath 2.0 JSON encoding (§3.3.3). -/
def omsJson (s : OMSymbol) : Json :=
  Json.mkObj [("kind", Json.str "OMS"), ("cd", Json.str s.cd), ("name", Json.str s.name)]

open Lean (Json) in
/-- An integer in the OpenMath 2.0 JSON encoding (§3.3.5.1). -/
def omiJson (z : Int) : Json :=
  Json.mkObj [("kind", Json.str "OMI"), ("integer", Json.num (Lean.JsonNumber.fromInt z))]

open Lean (Json) in
/-- An application in the OpenMath 2.0 JSON encoding (§3.3.9). -/
def omaJson (s : OMSymbol) (args : List Json) : Json :=
  Json.mkObj [("kind", Json.str "OMA"), ("applicant", omsJson s), ("arguments", Json.arr args.toArray)]

open Lean (Json)

mutual
/-- The expression in the normative OpenMath 2.0 JSON encoding.  Rule
variables are encoded as `OMV`; their binding is given by the enclosing rule.
A function metavariable is an `OMA` with an `OMV` applicant; the functions a
`bind` head takes are `OMBIND(fns1#lambda, [x], body)` objects. -/
def toOMJson : Expr → Json
  | .var n => Json.mkObj [("kind", Json.str "OMV"), ("name", Json.str n)]
  | .int z => omiJson z
  | .const c => omsJson c.symbol
  | .app1 op a => omaJson op.symbol [a.toOMJson]
  | .app2 op a b => omaJson op.symbol [a.toOMJson, b.toOMJson]
  | .pow a e => omaJson powerSymbol [a.toOMJson, e.toOMJson]
  -- an argument list cell outside an argument position (never produced by
  -- the generator) is encoded with the reserved `osr1#nil` and `osr1#cons`
  | .nil => omsJson ⟨"osr1", "nil"⟩
  | .cons a r => omaJson ⟨"osr1", "cons"⟩ [a.toOMJson, r.toOMJson]
  | .head s as => omaJson s (argsJson as)
  | .fn f as => Json.mkObj [("kind", Json.str "OMA"),
      ("applicant", Json.mkObj [("kind", Json.str "OMV"), ("name", Json.str f)]),
      ("arguments", Json.arr (argsJson as).toArray)]
  | .bind s x bs as => omaJson s (
      (argsJson bs).map (fun b => Json.mkObj [("kind", Json.str "OMBIND"),
        ("binder", omsJson ⟨"fns1", "lambda"⟩),
        ("variables", Json.arr #[Json.mkObj [("kind", Json.str "OMV"), ("name", Json.str x)]]),
        ("object", b)]) ++ argsJson as)
/-- The encodings of the elements of an argument list. -/
def argsJson : Expr → List Json
  | .cons a b => a.toOMJson :: argsJson b
  | _ => []
end

end Expr

end OSR
