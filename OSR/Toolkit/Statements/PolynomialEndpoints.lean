module

public import OSR.Expr
public import OSR.SymDeriv

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def cubicPrimitive : Expr :=
  let x := Expr.var "x"
  let pair := fun u v => Expr.app2 .mul (.var u) (.var v)
  let step := fun n u v => Expr.app2 .add (.app2 .mul (.int n) u) (.app2 .mul x v)
  let cubic := Expr.app2 .mul (.int 3) (pair "c" "e")
  let quad := step 4 (.app2 .add (pair "b" "e") (pair "c" "d")) cubic
  let lin := step 6 (.app2 .add (pair "a" "e") (pair "b" "d")) quad
  .app2 .div (.app2 .mul x (step 12 (pair "a" "d") lin)) (.int 12)

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def constantPower : Expr := .pow (.var "a") (.var "m")

end

end OSR.Toolkit.Statements
