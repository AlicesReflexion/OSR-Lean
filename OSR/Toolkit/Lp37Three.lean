module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Rewrite
public import OSR.Toolkit.LocalSimp.Lp37Three
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp37Three_readTwo _root_.OSR.Toolkit.lp37Three_readPlus _root_.OSR.Toolkit.lp37Three_readNegOne _root_.OSR.Toolkit.lp37Three_readMinus _root_.OSR.Toolkit.lp37Three_readCast
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem lp37Three_eval_recEnv_const {K : Expr} {holes : List String} (hKx : "x" ∉ K.varList)
    (hK : ∀ h ∈ holes, h ∉ K.varList) (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    eval I (recEnv env holes Φ "x" v) K = eval I env K ∧
      (Defined I (recEnv env holes Φ "x" v) K ↔ Defined I env K) := by
  have h' : ∀ n ∈ K.varList, recEnv env holes Φ "x" v n = env n := by
    intro n hn
    have hx : n ≠ "x" := fun h => hKx (h ▸ hn)
    have hh : n ∉ holes := fun h => hK n h hn
    simp [recEnv, Function.update, hx, hh]
  exact ⟨Calculus.eval_congr I K h', Calculus.defined_congr I K h'⟩

def lp37Three_product (a b : Expr) := Expr.app2 .mul a b

def sum (a b : Expr) := Expr.app2 .add a b

def lp37Three_holes := ["osrIntegral1","osrIntegral2","osrIntegral3"]

end

end OSR.Toolkit
